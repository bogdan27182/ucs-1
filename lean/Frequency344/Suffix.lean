import Frequency344.Bounds
import Frequency344.Rows

/-! The suffix estimate of Section 4.2 for a fixed order and a fixed cut. -/

noncomputable section
namespace Frequency344
open Finset
open Real (binEntropy log)
open scoped Classical

/-- The function G is convex. -/
theorem G_concave {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    ConcaveOn ℝ (Set.Icc 0 1) fun q => -G z q := by
  -- On [0, z] the difference h - tangent increases to zero.
  have inc {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ z) :
      binEntropy q - tangent z q ≤ binEntropy r - tangent z r := by
    rcases hqr.eq_or_lt with rfl | lt
    · exact le_rfl
    have pr := hq.trans_lt lt
    have t := entropy_le_tangent pr (hr.trans_lt hz') hq (hqr.trans (hr.trans hz'.le))
    have l₁ := Real.log_le_log pr hr
    have l₂ := Real.log_le_log (sub_pos.mpr hz') (sub_le_sub_left hr 1)
    rw [← tangent_self r]
    unfold tangent at *
    linarith only [t, mul_nonneg (sub_nonneg.mpr hqr)
      (add_nonneg (sub_nonneg.mpr l₁) (sub_nonneg.mpr l₂))]
  have eq {q : ℝ} : -G z q = binEntropy (min q z) - tangent z (min q z) := by
    unfold G
    split
    next h => rw [min_eq_left h.le]; ring
    next h => rw [min_eq_right (not_lt.mp h), tangent_self]; ring
  refine ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst => ?_⟩
  simp only [eq, smul_eq_mul]
  have ma : min a z ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min ha.1 hz.le, (min_le_left _ _).trans ha.2⟩
  have mb : min b z ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hb.1 hz.le, (min_le_left _ _).trans hb.2⟩
  have mid : s * min a z + t * min b z ≤ min (s * a + t * b) z := by
    apply le_min
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
    · have e : s * z + t * z = z := by rw [← add_mul, hst, one_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)).trans_eq e
  refine le_trans ?_ (inc (add_nonneg (mul_nonneg hs ma.1) (mul_nonneg ht mb.1)) mid (min_le_right _ _))
  have c := Real.strictConcave_binEntropy.concaveOn.2 ma mb hs ht hst
  simp only [smul_eq_mul] at c
  unfold tangent
  linear_combination c + Real.log (1 - z) * hst

/-- The maximum over the error in the proof of Lemma 4.1. -/
theorem J_le_G {z q d : ℝ} (hz : 0 < z) (hz' : z < 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hd' : d ≤ u q) : J (1 - q) d ≤ -((1 - q) * log (1 - z)) - d * log z - G z q := by
  have hq' := sub_nonneg.mpr hq.2
  unfold G
  split
  next lt =>
    have dq := hd'.trans (min_le_left _ _)
    rcases hq.1.eq_or_lt with rfl | pq
    · obtain rfl := le_antisymm dq hd
      simp [J, tangent]
    have t := J_le hq' hd pq (lt.trans hz')
    have l := Real.log_le_log pq lt.le
    rw [← tangent_self q]
    unfold tangent
    linarith only [t, mul_nonneg (sub_nonneg.mpr dq) (sub_nonneg.mpr l)]
  next => simpa using J_le hq' hd hz hz'

/-- The knot z_j and its constant a_j, chosen by the error with the label. -/
def knot (b : ℝ) : ℝ × ℝ :=
  if b ≤ 24 / 100 then (30 / 100, 501 / 10000) else (475 / 1000, 621 / 10000)

namespace Rows
variable {Ω α : Type*} [Fintype Ω] (m : Rows Ω α)

/-- The quantity P* of (4.3). -/
def excess (S : Set α) (i : α) : ℝ :=
  m.entLab S i + p * log (1 - (knot (m.err S i)).1) + m.err S i * log (knot (m.err S i)).1 +
    (knot (m.err S i)).2

/-- The quantity g of (4.3). -/
def gain (S : Set α) (i : α) : ℝ :=
  min ((m.ex fun ω => G (30 / 100) (m.Q S i ω)) - 501 / 10000)
    ((m.ex fun ω => G (475 / 1000) (m.Q S i ω)) - 621 / 10000)

/-- The excess A_M of the pairing bound over the entropy on the last coordinates. -/
def slack {n : ℕ} (order : Fin n → α) (r : ℕ) : ℝ :=
  ∑ k : Fin n, if r ≤ k.val then m.pair (seen order k) (order k) - m.entLab (seen order k) (order k) else 0

variable {m} {S : Set α} {i : α}

theorem gain_le (S : Set α) (i : α) (b : ℝ) :
    m.gain S i ≤ (m.ex fun ω => G (knot b).1 (m.x S i ω)) - (knot b).2 := by
  have step {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
      (m.ex fun ω => G z (m.Q S i ω)) ≤ m.ex fun ω => G z (m.x S i ω) := by
    have t := Space.coarser (m := m.toSpace) (f := fun ω => ind (i ∉ m.X ω)) (G_concave hz hz')
      (inf_le_inf_right (obs m.X S) m.finer) (fun ω => x_mem S i ω)
    rw [Space.ex_neg, Space.ex_neg] at t
    exact neg_le_neg_iff.mp t
  unfold gain knot
  split
  · exact (min_le_left _ _).trans (sub_le_sub_right (step (by norm_num) (by norm_num)) _)
  · exact (min_le_right _ _).trans (sub_le_sub_right (step (by norm_num) (by norm_num)) _)

/-- One unread coordinate of R. Here S is the set already read and S' the final prefix. -/
theorem unread {S' : Set α} (hS : S ⊆ S') (hp : m.prob i ≤ p) :
    m.excess S' i + m.gain S i ≤ m.entLab S' i - m.ex fun ω =>
      J (m.cond (m.past S) (fun ω => ind (i ∈ m.X ω)) ω)
        (m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω) := by
  obtain ⟨hz, hz'⟩ : 0 < (knot (m.err S' i)).1 ∧ (knot (m.err S' i)).1 < 1 := by
    unfold knot
    split <;> norm_num
  set z := (knot (m.err S' i)).1 with ez
  have point (ω : Ω) : J (m.cond (m.past S) (fun ω => ind (i ∈ m.X ω)) ω)
      (m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω) ≤
      -log (1 - z) * m.cond (m.past S) (fun ω => ind (i ∈ m.X ω)) ω -
        log z * m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω - G z (m.x S i ω) := by
    have e : m.cond (m.past S) (fun ω => ind (i ∈ m.X ω)) ω = 1 - m.x S i ω := by
      rw [x, Space.cond_not, sub_sub_cancel]
    have low : m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω ≤ u (m.x S i ω) := by
      have t := Space.jensen (m := m.toSpace) (s := m.past S) u_concave
        (f := m.x S' i) (fun _ => trivial) ω
      rwa [x, Space.cond_cond (past_mono hS)] at t
    rw [e]
    have t := J_le_G hz hz' (x_mem S i ω) (cond_error_mem S S' i ω).1 low
    linarith only [t]
  have t := Space.ex_mono (m := m.toSpace) point
  rw [Space.ex_sub, Space.ex_sub, Space.ex_mul, Space.ex_mul, Space.ex_cond, Space.ex_cond] at t
  have g := gain_le (m := m) S i (m.err S' i)
  have l := mul_le_mul_of_nonpos_right hp (Real.log_nonpos (sub_nonneg.mpr hz'.le)
    (by linarith only [hz] : 1 - z ≤ 1))
  unfold excess
  rw [← ez] at g ⊢
  change _ ≤ -log (1 - z) * m.prob i - log z * m.err S' i - _ at t
  linarith only [t, g, l]

/-- The suffix estimate at the cut k₀. The first r coordinates are those of R. -/
theorem suffix {n : ℕ} {order : Fin n → α} (all : Set.range order = m.V)
    (hp : ∀ i, m.prob i ≤ p) {k₀ r : ℕ} (h : k₀ ≤ r) (hr : r ≤ n) :
    ∑ k : Fin n, (if k₀ ≤ k.val ∧ k.val < r then
      m.excess (seen order k) (order k) + m.gain (seen order k₀) (order k) else 0) ≤ m.slack order r := by
  let S := seen order k₀
  let t (k : Fin n) : ℝ := m.ex fun ω =>
    J (m.cond (m.past S) (fun ω => ind (order k ∈ m.X ω)) ω)
      (m.cond (m.past S) (fun ω => u (m.x (S ∪ seen order k) (order k) ω)) ω)
  have hS : S ⊆ m.V := by
    rintro _ ⟨l, _, rfl⟩
    exact all ▸ Set.mem_range_self l
  have total : ∑ k : Fin n, (if k₀ ≤ k.val then m.entLab (seen order k) (order k) else 0) ≤
      ∑ k, t k := by
    have c := chain (m := m) (order := order) ∅ (h.trans hr)
    simp only [Set.mem_empty_iff_false, not_false_iff, ind_pos, one_mul, Set.sdiff_empty] at c
    rw [c, seen_end, all, past_full subset_rfl]
    exact average_pairing hS all
  have single (k : Fin n) : (if k₀ ≤ k.val ∧ k.val < r then
      m.excess (seen order k) (order k) + m.gain S (order k) else 0) + t k ≤
      (if k₀ ≤ k.val then m.entLab (seen order k) (order k) else 0) +
      if r ≤ k.val then m.pair (seen order k) (order k) - m.entLab (seen order k) (order k) else 0 := by
    by_cases h₀ : k₀ ≤ k.val
    · have e : S ∪ seen order k = seen order k := Set.union_eq_right.mpr (seen_mono order h₀)
      simp only [t, e]
      by_cases h₁ : k.val < r
      · rw [if_pos ⟨h₀, h₁⟩, if_pos h₀, if_neg (by omega)]
        linarith only [unread (m := m) (seen_mono order h₀) (hp (order k))]
      · rw [if_neg (fun q => h₁ q.2), if_pos h₀, if_pos (by omega)]
        linarith only [pair_bound (m := m) S (seen order k) (order k)]
    · have mem : order k ∈ S ∪ seen order k := .inl ⟨k, by omega, rfl⟩
      rw [if_neg (fun q => h₀ q.1), if_neg h₀, if_neg (by omega)]
      simp only [t, error_of_mem mem, J_zero_right, Space.ex_const, add_zero, le_refl]
  have s := sum_le_sum fun k (_ : k ∈ univ) => single k
  rw [sum_add_distrib, sum_add_distrib] at s
  unfold slack
  linarith only [s, total]

end Rows
end Frequency344
