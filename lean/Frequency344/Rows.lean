import Frequency344.Finite
import Frequency344.Pairing

/-! Section 3.2 and the first application of Lemma 3.1. A row is drawn with a
signal and a label. Given the label it is uniform on a union-closed family of
subsets of the core. -/

noncomputable section
namespace Frequency344
open Finset
open Real (binEntropy log)
open scoped Classical

section Pairing
/-! Concavity and monotonicity of J, see (2.1). -/

theorem J_zero_left (b : ℝ) : J 0 b = 0 := by simp [J]

theorem J_zero_right (a : ℝ) : J a 0 = 0 := by
  by_cases h : a = 0 <;> simp [J, h]

private theorem optimal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < b / (a + b) ∧ b / (a + b) < 1 ∧
      J a b = -(a * log (1 - b / (a + b))) - b * log (b / (a + b)) := by
  have hp := add_pos ha hb
  refine ⟨div_pos hb hp, (div_lt_one hp).mpr (by linarith only [ha]), J_eq ha.le hb.le ?_⟩
  field_simp
  ring

theorem J_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ J a b :=
  mul_nonneg (add_nonneg ha hb) (Real.binEntropy_nonneg (div_nonneg ha (add_nonneg ha hb))
    (div_le_one_of_le₀ (by linarith only [hb]) (add_nonneg ha hb)))

theorem J_mono {a b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ b') : J a b ≤ J a b' := by
  rcases ha.eq_or_lt with rfl | pa
  · simp only [J_zero_left, le_refl]
  rcases hb.eq_or_lt with rfl | pb
  · rw [J_zero_right]
    exact J_nonneg ha h
  obtain ⟨r₀, r₁, e⟩ := optimal pa (pb.trans_le h)
  rw [e]
  have t := J_le ha hb r₀ r₁
  have t' := mul_le_mul_of_nonpos_right h (Real.log_nonpos r₀.le r₁.le)
  linarith only [t, t']

theorem J_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) fun z => J z.1 z.2 := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ s t hs ht hst
  simp only [Set.mem_Ici] at ha hb ha' hb'
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | ps
  · obtain rfl : t = 1 := by linarith only [hst]
    simp
  rcases ht.eq_or_lt with rfl | pt
  · obtain rfl : s = 1 := by linarith only [hst]
    simp
  rcases (add_nonneg (mul_nonneg hs ha) (mul_nonneg ht ha')).eq_or_lt with e | pa
  · have e₁ := (mul_eq_zero.mp (le_antisymm (by linarith only [e, mul_nonneg ht ha'])
      (mul_nonneg hs ha))).resolve_left ps.ne'
    have e₂ := (mul_eq_zero.mp (le_antisymm (by linarith only [e, mul_nonneg hs ha])
      (mul_nonneg ht ha'))).resolve_left pt.ne'
    simp [e₁, e₂, J_zero_left]
  rcases (add_nonneg (mul_nonneg hs hb) (mul_nonneg ht hb')).eq_or_lt with e | pb
  · have e₁ := (mul_eq_zero.mp (le_antisymm (by linarith only [e, mul_nonneg ht hb'])
      (mul_nonneg hs hb))).resolve_left ps.ne'
    have e₂ := (mul_eq_zero.mp (le_antisymm (by linarith only [e, mul_nonneg hs hb])
      (mul_nonneg ht hb'))).resolve_left pt.ne'
    simp [e₁, e₂, J_zero_right]
  obtain ⟨r₀, r₁, e⟩ := optimal pa pb
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (J_le ha hb r₀ r₁) hs,
    mul_le_mul_of_nonneg_left (J_le ha' hb' r₀ r₁) ht]

theorem u_concave : ConcaveOn ℝ Set.univ u :=
  (concaveOn_id convex_univ).inf
    ((concaveOn_const (1 : ℝ) convex_univ).sub (convexOn_id convex_univ))

theorem u_mem {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : u q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨u_nonneg hq, (min_le_left _ _).trans hq.2⟩

end Pairing

/-- A random row with its signal and label. The core is V. Given the label the
row is uniform, and its trace on V runs through a union-closed family. -/
structure Rows (Ω α : Type*) [Fintype Ω] extends Space Ω where
  X : Ω → Set α
  V : Set α
  sig : Setoid Ω
  lab : Setoid Ω
  finer : lab ≤ sig
  even : ∀ ω ω', lab ω ω' → P ω = P ω'
  separate : ∀ ω ω', lab ω ω' → X ω ∩ V = X ω' ∩ V → ω = ω'
  join : ∀ ω ω', lab ω ω' → ∃ ω₁, lab ω ω₁ ∧ X ω₁ ∩ V = (X ω ∪ X ω') ∩ V

namespace Rows
variable {Ω α : Type*} [Fintype Ω] (m : Rows Ω α)

/-- The label and the symbols on S. -/
def past (S : Set α) : Setoid Ω := m.lab ⊓ obs m.X S

/-- The predictor with the label. -/
def x (S : Set α) (i : α) : Ω → ℝ := m.cond (m.past S) fun ω => ind (i ∉ m.X ω)

/-- The predictor without the label. -/
def Q (S : Set α) (i : α) : Ω → ℝ := m.cond (m.sig ⊓ obs m.X S) fun ω => ind (i ∉ m.X ω)

variable {m} {S T : Set α} {i : α}

theorem past_mono (h : S ⊆ T) : m.past T ≤ m.past S := inf_le_inf_left _ (obs_mono h)

theorem past_union : m.past S ⊓ obs m.X T = m.past (S ∪ T) := by
  rw [past, past, obs_union, inf_assoc]

theorem past_insert : m.past (insert i S) = bit (fun ω => i ∉ m.X ω) ⊓ m.past S := by
  rw [past, past, obs_insert, inf_left_comm]

theorem past_empty : m.past ∅ = m.lab := by rw [past, obs_empty, inf_top_eq]

theorem x_mem (S : Set α) (i : α) (ω : Ω) : m.x S i ω ∈ Set.Icc (0 : ℝ) 1 :=
  Space.cond_mem (fun _ => ind_mem _) ω

theorem Q_mem (S : Set α) (i : α) (ω : Ω) : m.Q S i ω ∈ Set.Icc (0 : ℝ) 1 :=
  Space.cond_mem (fun _ => ind_mem _) ω

/-- The number of points in the class of ω. -/
def size (S : Set α) (ω : Ω) : ℕ := (univ.filter fun ω' => m.past S ω ω').card

theorem mass_past (S : Set α) (ω : Ω) : m.mass (m.past S) ω = size (m := m) S ω * m.P ω := by
  unfold Space.mass Space.ex size
  simp only [ind, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_congr rfl fun ω' h => (m.even ω ω' (mem_filter.mp h).2.1).symm, sum_const,
    nsmul_eq_mul]

theorem size_pos (S : Set α) (ω : Ω) : (0 : ℝ) < size (m := m) S ω := by
  exact_mod_cast card_pos.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, (m.past S).refl ω⟩⟩

/-- Conditional probabilities given the past are fractions of a class. -/
theorem cond_past (S : Set α) (q : Ω → Prop) (ω : Ω) :
    m.cond (m.past S) (fun ω => ind (q ω)) ω =
      (((univ.filter fun ω' => m.past S ω ω').filter q).card : ℝ) / size (m := m) S ω := by
  unfold Space.cond
  rw [mass_past]
  have num : (m.ex fun ω' => ind (m.past S ω ω') * ind (q ω')) =
      ((univ.filter fun ω' => m.past S ω ω').filter q).card * m.P ω := by
    unfold Space.ex
    rw [← nsmul_eq_mul, ← sum_const, sum_filter, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : m.past S ω a <;> by_cases h' : q a <;> simp [ind, h, h']
    exact (m.even ω a h.1).symm
  rw [num, mul_div_mul_right _ _ (m.pos ω).ne']

/-- The conditional entropy of the row given the label and the symbols on S. -/
theorem left_over (S : Set α) :
    m.H ⊥ - m.H (m.past S) = m.ex fun ω => log (size (m := m) S ω) := by
  rw [Space.H_bot, Space.H, neg_sub_neg, ← Space.ex_sub]
  apply Space.ex_congr
  intro ω
  rw [mass_past, Real.log_mul (size_pos S ω).ne' (m.pos ω).ne', add_sub_cancel_right]

/-- Lemma 3.1 inside a class of the label and of the symbols on S. -/
theorem class_pairing (S : Set α) (hS : S ⊆ m.V) {n : ℕ} (order : Fin n → α)
    (all : Set.range order = m.V) (ω : Ω) :
    log (size (m := m) S ω) ≤ ∑ k, J (m.cond (m.past S) (fun ω => ind (order k ∈ m.X ω)) ω)
      (m.cond (m.past S) (fun ω => u (m.x (S ∪ seen order k) (order k) ω)) ω) := by
  let C := univ.filter fun ω' => m.past S ω ω'
  let f (ω' : Ω) : Set α := m.X ω' ∩ m.V
  have memC {a : Ω} : a ∈ C ↔ m.past S ω a := by simp [C]
  have memf {a : Ω} {j : α} (hj : j ∈ m.V) : j ∈ f a ↔ j ∈ m.X a := by simp [f, hj]
  have placed (k : Fin n) : order k ∈ m.V := all ▸ Set.mem_range_self k
  have inj : Set.InjOn f C := by
    intro a ha b hb h
    have hab := (m.past S).trans ((m.past S).symm (memC.mp ha)) (memC.mp hb)
    exact m.separate a b hab.1 h
  have ne : (C.image f).Nonempty := ⟨f ω, mem_image_of_mem f (memC.mpr ((m.past S).refl ω))⟩
  have closed : UnionClosed (C.image f) := by
    intro A hA D hD
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hD
    have hab := (m.past S).trans ((m.past S).symm (memC.mp ha)) (memC.mp hb)
    obtain ⟨d, hd, e⟩ := m.join a b hab.1
    refine mem_image.mpr ⟨d, memC.mpr ((m.past S).trans (memC.mp ha) ⟨hd, ?_⟩), ?_⟩
    · refine obs_iff.mpr fun j hj => ?_
      have ed := Set.ext_iff.mp e j
      have eb := obs_iff.mp hab.2 j hj
      simp only [Set.mem_inter_iff, Set.mem_union, hS hj, and_true] at ed
      rw [ed, ← eb, or_self]
    · rw [← Set.union_inter_distrib_right]
      exact e
  have weighted (g : Set α → ℝ) : rowAvg (C.image f) g = m.cond (m.past S) (g ∘ f) ω := by
    unfold rowAvg Space.cond
    rw [card_image_of_injOn inj, sum_image inj, mass_past]
    have num : (m.ex fun ω' => ind (m.past S ω ω') * (g ∘ f) ω') = (∑ a ∈ C, g (f a)) * m.P ω := by
      unfold Space.ex
      simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      rw [← sum_filter, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [← m.even ω a (memC.mp ha).1, mul_comm]
      rfl
    rw [num, mul_div_mul_right _ _ (m.pos ω).ne']
    rfl
  have prefixes {a : Ω} (ha : a ∈ C) (k : Fin n) :
      absence (C.image f) (seen order k) (order k) (f a) = m.x (S ∪ seen order k) (order k) a := by
    have sub : seen order k ⊆ m.V := by
      rintro _ ⟨l, _, rfl⟩
      exact placed l
    have e : (C.image f).filter (fun D => D ∩ seen order k = f a ∩ seen order k) =
        (univ.filter fun b => m.past (S ∪ seen order k) a b).image f := by
      rw [filter_image]
      congr 1
      ext b
      rw [mem_filter, memC, mem_filter, ← past_union, Set.ext_iff]
      have agree : (∀ j, j ∈ f b ∩ seen order k ↔ j ∈ f a ∩ seen order k) ↔
          obs m.X (seen order k) a b := by
        rw [obs_iff]
        refine forall_congr' fun j => ?_
        by_cases hj : j ∈ seen order k
        · simp only [Set.mem_inter_iff, hj, and_true, memf (sub hj), forall_true_left, iff_comm]
        · simp [hj]
      rw [agree]
      exact ⟨fun h => ⟨mem_univ _, (m.past S).trans ((m.past S).symm (memC.mp ha)) h.1, h.2⟩,
        fun h => ⟨(m.past S).trans (memC.mp ha) h.2.1, h.2.2⟩⟩
    have sub' : ∀ b ∈ univ.filter (fun b => m.past (S ∪ seen order k) a b), b ∈ C := fun b hb =>
      memC.mpr ((m.past S).trans (memC.mp ha) (past_mono Set.subset_union_left (mem_filter.mp hb).2))
    have top : ((univ.filter fun b => m.past (S ∪ seen order k) a b).image f).filter
        (fun D => order k ∉ D) =
        ((univ.filter fun b => m.past (S ∪ seen order k) a b).filter
          fun b => order k ∉ m.X b).image f := by
      ext D
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, h⟩
        exact ⟨b, ⟨hb, fun h' => h ((memf (placed k)).mpr h')⟩, rfl⟩
      · rintro ⟨b, ⟨hb, h⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, fun h' => h ((memf (placed k)).mp h')⟩
    unfold absence x
    rw [cond_past, e, top, card_image_of_injOn (inj.mono sub'),
      card_image_of_injOn (inj.mono fun b hb => sub' b (mem_filter.mp hb).1)]
    unfold size
    congr!
  have t := pairing closed ne order (fun A hA D hD h => by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := mem_image.mp hD
    rw [all] at h
    simpa [f, Set.inter_assoc] using h)
  rw [card_image_of_injOn inj] at t
  refine t.trans_eq (sum_congr rfl fun k _ => ?_)
  rw [weighted, weighted]
  congr 1
  · refine congrArg (fun g => m.cond (m.past S) g ω) (funext fun a => ?_)
    simp only [Function.comp_apply, memf (placed k)]
    rfl
  · unfold Space.cond
    congr 1
    refine Space.ex_congr fun a => ?_
    by_cases h : m.past S ω a
    · simp only [Function.comp_apply, prefixes (memC.mpr h)]
    · simp only [ind_neg h, zero_mul]

end Rows

/-! Telescoping along an order of exposure. -/

theorem telescope {n : ℕ} (f : ℕ → ℝ) {k₀ : ℕ} (h : k₀ ≤ n) :
    ∑ k : Fin n, (if k₀ ≤ k.val then f (k.val + 1) - f k.val else 0) = f n - f k₀ := by
  let g (k : ℕ) := f (max k₀ k)
  have e (k : Fin n) : (if k₀ ≤ k.val then f (k.val + 1) - f k.val else 0) =
      g (k.val + 1) - g k.val := by
    simp only [g]
    split
    next l => rw [max_eq_right l, max_eq_right (by omega)]
    next l => rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
  rw [sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k),
    sum_range_sub]
  simp only [g, max_eq_right h, max_eq_left (Nat.zero_le k₀)]

theorem seen_succ {α : Type*} {n : ℕ} (order : Fin n → α) (k : Fin n) :
    seen order (k.val + 1) = insert (order k) (seen order k.val) := by
  ext a
  simp only [seen, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with e | e
    · exact .inl (congrArg order (Fin.ext e))
    · exact .inr ⟨l, e, rfl⟩
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨k, Nat.lt_succ_self _, rfl⟩
    · exact ⟨l, by omega, rfl⟩

theorem seen_mono {α : Type*} {n : ℕ} (order : Fin n → α) {k l : ℕ} (h : k ≤ l) :
    seen order k ⊆ seen order l := by
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, hj.trans_le h, rfl⟩

namespace Rows
variable {Ω α : Type*} [Fintype Ω] (m : Rows Ω α)

/-- The probability of the coordinate i. -/
def prob (i : α) : ℝ := m.ex fun ω => ind (i ∈ m.X ω)

/-- The entropy of the coordinate i given the signal and the symbols on S. -/
def ent (S : Set α) (i : α) : ℝ := m.ex fun ω => binEntropy (m.Q S i ω)

/-- The same entropy when the label is also given. -/
def entLab (S : Set α) (i : α) : ℝ := m.ex fun ω => binEntropy (m.x S i ω)

/-- The error b of the predictor with the label. -/
def err (S : Set α) (i : α) : ℝ := m.ex fun ω => u (m.x S i ω)

/-- The term J_i of Section 3.3. -/
def pair (S : Set α) (i : α) : ℝ := J (m.prob i) (m.err S i)

variable {m} {S : Set α} {i : α} {n : ℕ} {order : Fin n → α}

theorem x_of_mem (hi : i ∈ S) (ω : Ω) : m.x S i ω = ind (i ∉ m.X ω) := by
  refine Space.cond_of_known (g := fun ω => ind (i ∉ m.X ω)) (fun a b h => ?_) ω
  change ind (i ∉ m.X a) = ind (i ∉ m.X b)
  rw [obs_iff.mp h.2 i hi]

theorem u_ind (q : Prop) : u (ind q) = 0 := by
  by_cases h : q <;> simp [u, ind, h]

theorem past_full (h : m.V ⊆ S) : m.past S = ⊥ := by
  ext a b
  constructor
  · intro k
    refine m.separate a b k.1 (Set.ext fun j => ?_)
    simp only [Set.mem_inter_iff, and_congr_left_iff]
    exact fun hj => obs_iff.mp k.2 j (h hj)
  · rintro rfl
    exact (m.past S).refl _

theorem H_step (S : Set α) (i : α) : m.H (m.past (insert i S)) - m.H (m.past S) = m.entLab S i := by
  rw [past_insert, Space.H_bit]
  rfl

/-- The chain rule given the label, for the symbols outside D. -/
theorem chain (D : Set α) {k₀ : ℕ} (hk : k₀ ≤ n) :
    ∑ k : Fin n, (if k₀ ≤ k.val then ind (order k ∉ D) * m.entLab (seen order k \ D) (order k) else 0) =
      m.H (m.past (seen order n \ D)) - m.H (m.past (seen order k₀ \ D)) := by
  rw [← telescope (fun k => m.H (m.past (seen order k \ D))) hk]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [seen_succ]
  by_cases h : order k ∈ D
  · rw [Set.insert_sdiff_of_mem _ h, sub_self, ind_neg (not_not.mpr h), zero_mul]
  · rw [Set.insert_sdiff_of_notMem _ h, H_step, ind_pos h, one_mul]

/-- The chain rule given the signal alone. -/
theorem chain_signal :
    ∑ k : Fin n, m.ent (seen order k) (order k) =
      m.H (m.sig ⊓ obs m.X (Set.range order)) - m.H m.sig := by
  have t := telescope (fun k => m.H (m.sig ⊓ obs m.X (seen order k))) (Nat.zero_le n)
  simp only [Nat.zero_le, if_true, seen_end, seen_zero, obs_empty, inf_top_eq] at t
  rw [← t]
  refine sum_congr rfl fun k _ => ?_
  rw [seen_succ, obs_insert, inf_left_comm, Space.H_bit]
  rfl

/-- Lemma 3.1 given the label and the symbols on S, on average. -/
theorem average_pairing (hS : S ⊆ m.V) (all : Set.range order = m.V) :
    m.H ⊥ - m.H (m.past S) ≤ ∑ k, m.ex fun ω =>
      J (m.cond (m.past S) (fun ω => ind (order k ∈ m.X ω)) ω)
        (m.cond (m.past S) (fun ω => u (m.x (S ∪ seen order k) (order k) ω)) ω) := by
  rw [left_over, ← Space.ex_sum]
  exact Space.ex_mono fun ω => class_pairing S hS order all ω

theorem error_of_mem {S' : Set α} (hi : i ∈ S') (ω : Ω) :
    m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω = 0 := by
  simp only [x_of_mem hi, u_ind]
  exact Space.cond_const 0 ω

theorem cond_error_mem (S S' : Set α) (i : α) (ω : Ω) :
    m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω ∈ Set.Icc (0 : ℝ) 1 :=
  Space.cond_mem (fun ω => u_mem (x_mem S' i ω)) ω

theorem pair_bound (S S' : Set α) (i : α) :
    (m.ex fun ω => J (m.cond (m.past S) (fun ω => ind (i ∈ m.X ω)) ω)
      (m.cond (m.past S) (fun ω => u (m.x S' i ω)) ω)) ≤ m.pair S' i := by
  have t := Space.jensen_ex_pair (m := m.toSpace) (f := m.cond (m.past S) fun ω => ind (i ∈ m.X ω))
    (g := m.cond (m.past S) fun ω => u (m.x S' i ω)) J_concave fun ω =>
    ⟨(Space.cond_mem (fun _ => ind_mem _) ω).1, (cond_error_mem S S' i ω).1⟩
  rwa [Space.ex_cond, Space.ex_cond] at t

/-- Inequality (3.2). -/
theorem first_pairing (all : Set.range order = m.V) :
    m.H ⊥ - m.H m.lab ≤ ∑ k : Fin n, m.pair (seen order k) (order k) := by
  have t := average_pairing (m := m) (S := ∅) (Set.empty_subset _) all
  rw [past_empty] at t
  refine t.trans (sum_le_sum fun k _ => ?_)
  have b := pair_bound (m := m) ∅ (∅ ∪ seen order k) (order k)
  rw [Set.empty_union] at b ⊢
  simpa only [past_empty] using b

end Rows
end Frequency344
