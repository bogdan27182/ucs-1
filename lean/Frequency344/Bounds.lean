import Frequency344.StripData
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local part of the proof. Only the validity of the supplied lower scores
as bounds on entropy expressions is external. All numerical strip tests below
are decided by the kernel on integers. -/

noncomputable section
namespace Frequency344

def p : ℝ := 4042 / 10000
def B : ℝ := 765 / 1000
def c : ℝ := 1316 / 10000
def γ : ℝ := 123628 / 1000000
def γm : ℝ := 13507492448 / 100000000000
def ρ : ℝ := 344 / 1000000
def w : ℝ := 1 - γ / γm
def K : ℝ := B + γ + 1 / 2

/-- Inequality (7.1) for the reserve, and the identity used to mix the two experiments. -/
theorem reserve : 84745 / 1000000 ≤ w ∧ w < 1 ∧ (1 - w) * γm = γ := by
  norm_num [w, γ, γm]

/-- Passing from the two resampling scores to the mixed score. -/
theorem mix_bound {sm s₀ correction zm v₀ : ℝ}
    (hm : zm ≤ sm + γm * correction) (hu : v₀ ≤ s₀) :
    (1 - w) * zm + w * v₀ ≤ (1 - w) * sm + w * s₀ + γ * correction := by
  have hw : 0 ≤ w := by linarith [reserve.1]
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr reserve.2.1.le
  calc
    _ ≤ (1 - w) * (sm + γm * correction) + w * s₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hm hw') (mul_le_mul_of_nonneg_left hu hw)
    _ = _ := by rw [mul_add, ← mul_assoc (1 - w) γm, reserve.2.2]; ring

inductive Node where
  | middle | late | early0 | half | early1
  deriving DecidableEq, Repr

def Table.node : Table → Node
  | .M => .middle
  | .R1 => .late
  | .R2 | .R3 => .early0
  | .R6 | .R7 => .half
  | .R4 | .R5 => .early1

/-- The offsets of Table 2 in units of 10⁻⁷. The same integer is used for both
indices at each early node. -/
def Node.units : Node → ℤ
  | .middle => 0
  | .late => 0
  | .early0 => 150
  | .half => 0
  | .early1 => -150

def offset (j : Node) : ℝ := j.units / 10000000

def Table.left (t : Table) : ℕ := if t = .M then 12000000 else 58000000
/-- The tables for the early nodes stop at 0.675, see (2.3). -/
def Table.right : Table → ℕ
  | .M => 58000000
  | .R1 => 70000000
  | _ => 67500000

def contiguous (last stop : ℕ) : List Strip → Bool
  | [] => last == stop
  | r :: rs => (last == r.lo) && (r.lo < r.hi) && contiguous r.hi stop rs

/-- The last column of Table 2, in units of 10⁻¹². -/
def Node.rate : Node → ℤ
  | .middle => 344357878
  | .late => 344895751
  | .early0 => 470684276
  | .half => 358113328
  | .early1 => 355283735

def ratePass (t : Table) (r : Strip) : Bool :=
  decide (t.node.rate * (r.hi : ℤ) ≤ 1000000 * ((r.score : ℤ) - 10000000 * t.node.units))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem rate_column (t : Table) : (strips t).all (ratePass t) = true := by
  cases t <;> decide

/-- A table at each node in which the supplied scores attain the printed
rate. The other table at a paired node is also checked by rate_column. -/
def witnessTable : Node → Table
  | .middle => .M
  | .late => .R1
  | .early0 => .R2
  | .half => .R6
  | .early1 => .R4

def attainsRate (j : Node) (r : Strip) : Bool :=
  decide (1000000 * ((r.score : ℤ) - 10000000 * j.units) < (j.rate + 1) * r.hi)

set_option maxRecDepth 4096 in
theorem printed_rates (j : Node) :
    (witnessTable j).node = j ∧
    (strips (witnessTable j)).any (attainsRate j) = true := by
  cases j <;> decide

/-- With both sides multiplied by 10^14 this is inequality (6.4), z ≥ ρ r + O. -/
def passes (t : Table) (r : Strip) : Bool :=
  decide (344 * (r.hi : ℤ) + 10000000 * t.node.units ≤ (r.score : ℤ))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_strips (t : Table) :
    contiguous t.left t.right (strips t) = true ∧
    (strips t).all (passes t) = true := by
  cases t <;> decide

def Strip.contains (r : Strip) (e : ℝ) : Prop :=
  r.lo ≤ 100000000 * e ∧ 100000000 * e ≤ r.hi

def Strip.lower (r : Strip) : ℝ := r.score / 100000000000000

theorem covers {rows : List Strip} {a b : ℕ} {e : ℝ}
    (hc : contiguous a b rows = true) (hle : a < b)
    (lo : a ≤ 100000000 * e) (hi : 100000000 * e ≤ b) :
    ∃ r ∈ rows, r.contains e := by
  induction rows generalizing a with
  | nil =>
    simp [contiguous] at hc
    exact (hle.ne hc).elim
  | cons r rs ih =>
    simp only [contiguous, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rw [hc.1.1] at lo
    by_cases h : 100000000 * e ≤ r.hi
    · exact ⟨r, List.mem_cons_self, lo, h⟩
    · have hlt : (r.hi : ℝ) < b := lt_of_lt_of_le (lt_of_not_ge h) hi
      have hnat : r.hi < b := by exact_mod_cast hlt
      obtain ⟨s, hs, he⟩ := ih hc.2 hnat (le_of_not_ge h)
      exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

/-- Every entropy in the prescribed closed interval has an available strip. -/
theorem covered (t : Table) {e : ℝ} (lo : t.left ≤ 100000000 * e)
    (hi : 100000000 * e ≤ t.right) : ∃ r ∈ strips t, r.contains e :=
  covers (all_strips t).1 (by cases t <;> decide) lo hi

theorem strip_inequality {t : Table} {r : Strip} {e : ℝ}
    (hr : r ∈ strips t) (he : r.contains e) :
    ρ * e + offset t.node ≤ r.lower := by
  have h := List.all_eq_true.mp (all_strips t).2 r hr
  simp only [passes, decide_eq_true_eq] at h
  have h' : 344 * (r.hi : ℝ) + 10000000 * (t.node.units : ℝ) ≤ (r.score : ℝ) := by
    exact_mod_cast h
  unfold ρ offset Strip.lower
  linarith only [h', he.2]

end Frequency344
