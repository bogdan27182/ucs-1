import Frequency344.Balance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Conditional signal entropies for a finite set of rows. All logarithms
are natural. Shannon entropy is computed from the actual finite law. -/

noncomputable section
namespace Frequency344
open scoped Classical
universe u v
variable {α : Type u} {β : Type v}

def UnionClosed (F : Finset (Set α)) : Prop :=
  ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F

/-- Distribution of an observation of a uniform input from S. -/
def law (S : Finset α) (f : α → β) (y : β) : ℝ :=
  (∑ x ∈ S, if f x = y then (1 : ℝ) else 0) / S.card

def entropy (S : Finset α) (f : α → β) : ℝ :=
  ∑ y ∈ S.image f, -(law S f y) * Real.log (law S f y)

theorem law_sum {S : Finset α} (hs : S.Nonempty) (f : α → β) :
    ∑ y ∈ S.image f, law S f y = 1 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold law
  rw [← Finset.sum_div, Finset.sum_comm]
  have hi (x : α) (hx : x ∈ S) :
      (∑ y ∈ S.image f, if f x = y then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem f hx)]
  rw [Finset.sum_congr rfl hi]
  simp [hn]

private theorem tangent {n q : ℝ} (hn : 0 < n) (hq : 0 ≤ q) :
    -q * Real.log q ≤ q * Real.log n + n⁻¹ - q := by
  rcases hq.eq_or_lt with he | hp
  · rw [← he]
    simpa using (inv_pos.mpr hn).le
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn hp))
  rw [Real.log_inv, Real.log_mul hn.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_inv, mul_comm n⁻¹, ← mul_assoc, mul_inv_cancel₀ hp.ne'] at h'
  linarith only [h']

theorem entropy_le_log {S : Finset α} (hs : S.Nonempty) (f : α → β) :
    entropy S f ≤ Real.log (S.image f).card := by
  have hn : 0 < ((S.image f).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (hs.image f)
  let n : ℝ := (S.image f).card
  calc
    _ ≤ ∑ y ∈ S.image f, (law S f y * Real.log n + n⁻¹ - law S f y) := by
      apply Finset.sum_le_sum
      intro y _
      apply tangent hn
      unfold law
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, law_sum hs,
          Finset.sum_const, nsmul_eq_mul]
      dsimp [n]
      rw [mul_inv_cancel₀ hn.ne']
      ring

theorem entropy_id {S : Finset α} (hs : S.Nonempty) :
    entropy S id = Real.log S.card := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have hi (x : α) (hx : x ∈ S) : law S id x = (S.card : ℝ)⁻¹ := by
    unfold law
    simp only [id_eq, Finset.sum_ite_eq', if_pos hx, one_div]
  unfold entropy
  rw [Finset.image_id]
  calc
    _ = ∑ _x ∈ S, (S.card : ℝ)⁻¹ * Real.log S.card := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hi x hx, Real.log_inv, neg_mul_neg]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem entropy_const {S : Finset α} (hs : S.Nonempty) (b : β) :
    entropy S (fun _ => b) = 0 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold entropy
  rw [Finset.image_const hs]
  simp [law, hn]

variable {G : Finset (Set α)}

def pairUnion (q : Set α × Set α) := q.1 ∪ q.2

theorem union_support (hu : UnionClosed G) :
    (G ×ˢ G).image pairUnion = G := by
  apply Finset.Subset.antisymm
  · rw [Finset.image_subset_iff]
    intro q hq
    exact hu _ (Finset.mem_product.mp hq).1 _ (Finset.mem_product.mp hq).2
  · intro A ha
    exact Finset.mem_image.mpr ⟨(A, A), Finset.mem_product.mpr ⟨ha, ha⟩, Set.union_self A⟩

/-- Conditional entropy given the two activation signals. The inactive
branch is deterministic. The two single-signal branches are uniform. -/
def unionEntropy (G : Finset (Set α)) (t : ℝ) : ℝ :=
  (t * (1 - t) + (1 - t) * t) * entropy G id + t^2 * entropy (G ×ˢ G) pairUnion

theorem union_cap (hu : UnionClosed G) (hg : G.Nonempty) (t : ℝ) :
    unionEntropy G t ≤ (2 * t - t^2) * Real.log G.card := by
  have hh := entropy_le_log (hg.product hg) pairUnion
  erw [union_support hu] at hh
  unfold unionEntropy
  rw [entropy_id hg]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

/-- Conditional entropy of the coordinates in V, given the signal. -/
def projectionH (G : Finset (Set α)) (t : ℝ) (V : Set α) : ℝ :=
  t * entropy G (fun A => A ∩ V)

theorem projection_empty (hg : G.Nonempty) (t : ℝ) :
    projectionH G t ∅ = 0 := by
  simp [projectionH, entropy_const hg]

theorem projection_univ (hg : G.Nonempty) (t : ℝ) :
    projectionH G t Set.univ = t * Real.log G.card := by
  simp only [projectionH, Set.inter_univ]
  exact congrArg (t * ·) (entropy_id hg)

def seen {n : ℕ} (order : Fin n → α) (j : ℕ) : Set α :=
  {x | ∃ i : Fin n, i.val < j ∧ order i = x}

theorem seen_zero {n : ℕ} (order : Fin n → α) : seen order 0 = ∅ := by
  ext x
  simp [seen]

theorem seen_end {n : ℕ} (order : Fin n → α) : seen order n = Set.range order := by
  ext x
  simp [seen]

/-- Every public outcome reads the same core, in a possibly different
order. Conditional entropies are differences of joint entropies. -/
structure Exposure (G : Finset (Set α)) (t : ℝ) (d : Experiment) where
  core : Set α
  order : Fin d.outcomes → Fin d.coreSize → α
  distinct : ∀ a, Function.Injective (order a)
  allCore : ∀ a, Set.range (order a) = core
  step : ∀ a i, (d.entry i a).entropy =
    projectionH G t (seen (order a) (i.val + 1)) - projectionH G t (seen (order a) i.val)

def Exposure.tailH {t : ℝ} {d : Experiment} (x : Exposure G t d) : ℝ :=
  projectionH G t Set.univ - projectionH G t x.core

theorem exposure_chain {t : ℝ} {d : Experiment} (x : Exposure G t d)
    (hg : G.Nonempty) (a : Fin d.outcomes) :
    ∑ i, (d.entry i a).entropy = t * Real.log G.card - x.tailH := by
  let f (j : ℕ) := projectionH G t (seen (x.order a) j)
  calc
    _ = ∑ i : Fin d.coreSize, (f (i.val + 1) - f i.val) :=
      Finset.sum_congr rfl fun i _ => x.step a i
    _ = f d.coreSize - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j), Finset.sum_range_sub]
    _ = _ := by
      unfold f Exposure.tailH
      rw [seen_zero, seen_end, x.allCore, projection_empty hg, projection_univ hg]
      ring

/-- External estimates from Shao and Zhou and the revised numerical files.
The law of the union, the core entropies and T are fixed by the family
and exposure. The remaining real parameters are A and the total tail score. -/
structure External (G : Finset (Set α)) (t : ℝ) (d : Experiment)
    (x : Exposure G t d) (A tail : ℝ) : Prop where
  supported : ∀ i a, (d.entry i a).supported
  resampling : d.total Entry.score + tail ≤ B * (unionEntropy G t - t * Real.log G.card) +
    ((2 * t - t^2) * Real.log G.card - t * Real.log G.card) / 2
  cost : d.total Entry.correction ≤ unionEntropy G t - t * Real.log G.card + A
  tailBound : ρ * x.tailH + γ * A ≤ tail

theorem External.estimates {t : ℝ} {d : Experiment} {x : Exposure G t d} {A tail : ℝ}
    (h : External G t d x A tail) (hu : UnionClosed G) (hg : G.Nonempty) :
    Estimates d (t * Real.log G.card) (unionEntropy G t)
      ((2 * t - t^2) * Real.log G.card) x.tailH A tail :=
  ⟨h.supported, exposure_chain x hg, union_cap hu hg t, h.resampling, h.cost, h.tailBound⟩

end Frequency344
