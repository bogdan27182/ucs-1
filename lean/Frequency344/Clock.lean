import Frequency344.Mixing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Marginal probabilities obtained by stochastic rounding of 5u, where
u is a uniform clock. Conditional on the node the entropy interval and the
ordinary index can have an arbitrary joint law. -/

noncomputable section
namespace Frequency344
open intervalIntegral

def lateMass : ℝ := ∫ _ in (1/5 : ℝ)..1, (1 : ℝ)
def zeroMass : ℝ := ∫ u in (0 : ℝ)..(1/10), (1 - 10 * u)
def halfMass : ℝ := (∫ u in (0 : ℝ)..(1/10), 10 * u) +
                     (∫ u in (1/10 : ℝ)..(1/5), (2 - 10 * u))
def oneMass : ℝ := ∫ u in (1/10 : ℝ)..(1/5), (10 * u - 1)

theorem clock_integrals :
    lateMass = 16 / 20 ∧ zeroMass = 1 / 20 ∧ halfMass = 2 / 20 ∧ oneMass = 1 / 20 := by
  have hc (a b k : ℝ) : IntervalIntegrable (fun _ => k) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  have hl (a b : ℝ) : IntervalIntegrable (fun u => 10 * u) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  unfold lateMass zeroMass halfMass oneMass
  rw [integral_sub (hc _ _ _) (hl _ _), integral_sub (hc _ _ _) (hl _ _),
      integral_sub (hl _ _) (hc _ _ _)]
  have hi (a b : ℝ) : (∫ x in a..b, 10 * x) = 10 * ((b^2 - a^2) / 2) := by
    rw [intervalIntegral.integral_const_mul 10 (fun x => x), integral_id]
  norm_num [hi, integral_const, smul_eq_mul]

/- At each coordinate the order and node outcomes can be grouped into
finitely many cells. This sum uses their probabilities, with no restriction
on how other data depend on the cell. -/
variable {Ω : Type} [Fintype Ω]

def avg (prob f : Ω → ℝ) : ℝ := ∑ a, prob a * f a

/-- The clock averaging lemma, for any finite law and any node margins. -/
theorem exists_balanced_offsets {ι : Type} [Fintype ι] (q d : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    (∃ b : ι → ℝ, (∀ i, b i ≤ d i) ∧ avg q b = 0) ↔ 0 ≤ avg q d := by
  constructor
  · rintro ⟨b, hb, hz⟩
    rw [← hz]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hq i)
  · intro h
    refine ⟨fun i => d i - avg q d, fun i => sub_le_self _ h, ?_⟩
    change ∑ i, q i * (d i - avg q d) = 0
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    exact sub_self _

def mass (prob : Ω → ℝ) (J : Ω → Node) (j : Node) : ℝ :=
  avg prob fun a => if J a = j then 1 else 0

def ClockLaw (prob : Ω → ℝ) (J : Ω → Node) : Prop :=
  (∀ a, J a = .middle) ∨
  (mass prob J .late = lateMass ∧ mass prob J .early0 = zeroMass ∧
   mass prob J .half = halfMass ∧ mass prob J .early1 = oneMass)

private theorem expand_offset (j : Node) :
    offset j = (0 * (if j = .late then 1 else 0) +
                150 * (if j = .early0 then 1 else 0) +
                0 * (if j = .half then 1 else 0) +
                (-150) * (if j = .early1 then 1 else 0)) / 10000000 := by
  cases j <;> simp +decide [offset, Node.units]

theorem mean_offset {prob : Ω → ℝ} {J : Ω → Node} (h : ClockLaw prob J) :
    avg prob (fun a => offset (J a)) = 0 := by
  rcases h with hm | ⟨hl, hz, hh, ho⟩
  · simp [avg, hm, offset, Node.units]
  calc
    _ = (0 * mass prob J .late + 150 * mass prob J .early0 +
          0 * mass prob J .half + (-150) * mass prob J .early1) / 10000000 := by
        unfold mass avg
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        simp only [expand_offset]
        ring
    _ = 0 := by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := clock_integrals
        rw [hl, hz, hh, ho, h₁, h₂, h₃, h₄]
        norm_num

/-- The order-dependent data for one core coordinate. -/
structure Entry where
  table : Table
  entropy : ℝ
  marked : ℝ
  unmarked : ℝ
  khat : ℝ

def Entry.score (x : Entry) : ℝ := (1 - w) * x.marked + w * x.unmarked

def Entry.correction (x : Entry) : ℝ := c * x.entropy - x.khat

/-- This is the external input from the local entropy estimates and the
rectangle computations. No inequality involving the offset is assumed. -/
def Entry.supported (x : Entry) : Prop :=
  ∃ r ∈ strips x.table, r.contains x.entropy ∧
    LocalBounds r x.entropy x.marked x.unmarked x.correction

theorem pointwise {x : Entry} (h : x.supported) :
    ρ * x.entropy + offset x.table.node ≤ x.score + γ * x.correction := by
  obtain ⟨r, hr, he, hs⟩ := h
  exact (strip_inequality hr he).trans (mixed_strip hr he hs)

/-- Averaged replacement for (3.8) of Shao and Zhou at a single coordinate. -/
theorem coordinate {prob : Ω → ℝ} {x : Ω → Entry}
    (hp : ∀ a, 0 ≤ prob a)
    (hc : ClockLaw prob (fun a => (x a).table.node))
    (hs : ∀ a, (x a).supported) :
    ρ * avg prob (fun a => (x a).entropy) ≤
    avg prob (fun a => (x a).score) + γ * avg prob (fun a => (x a).correction) := by
  rw [← add_zero (ρ * _), ← mean_offset hc]
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  simpa only [mul_add, mul_left_comm (prob a) ρ, mul_left_comm (prob a) γ]
    using mul_le_mul_of_nonneg_left (pointwise (hs a)) (hp a)

end Frequency344
