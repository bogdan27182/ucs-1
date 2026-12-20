import Frequency344.Rows

/-! Two independent rows X and Y: the mask of Section 3.2, inequality (3.3),
Lemma 3.3 and inequality (3.4). -/

noncomputable section
namespace Frequency344
open Finset
open Real (binEntropy log)
open scoped Classical

/-- The function j of Section 3.3. -/
def j (v : ℝ) : ℝ := J (1 - v) (u v)

theorem j_concave : ConcaveOn ℝ (Set.Icc 0 1) j := by
  refine ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst => ?_⟩
  have ua := u_mem ha
  have ub := u_mem hb
  have c := J_concave.2 (x := (1 - a, u a)) ⟨sub_nonneg.mpr ha.2, ua.1⟩ (y := (1 - b, u b))
    ⟨sub_nonneg.mpr hb.2, ub.1⟩ hs ht hst
  have m := u_concave.2 (x := a) trivial (y := b) trivial hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at c m
  have e : 1 - (s * a + t * b) = s * (1 - a) + t * (1 - b) := by linear_combination (-1 : ℝ) * hst
  simp only [j, smul_eq_mul]
  rw [e]
  exact c.trans (J_mono (add_nonneg (mul_nonneg hs (sub_nonneg.mpr ha.2))
    (mul_nonneg ht (sub_nonneg.mpr hb.2))) (add_nonneg (mul_nonneg hs ua.1) (mul_nonneg ht ub.1)) m)

namespace Rows
variable {Ω α : Type*} [Fintype Ω] (m : Rows Ω α)

/-- Two independent rows with their signals and labels. -/
def two : Space (Ω × Ω) := m.toSpace.prod m.toSpace

/-- The union of the two rows. -/
def join₂ (ω : Ω × Ω) : Set α := m.X ω.1 ∪ m.X ω.2

/-- The signals, the labels and the symbols of the union on S. -/
def unionPast (S : Set α) : Setoid (Ω × Ω) := m.lab.prod m.lab ⊓ obs m.join₂ S

/-- The same information together with the symbols of the second row on S. -/
def maskPast (S : Set α) : Setoid (Ω × Ω) := m.unionPast S ⊓ obs (fun ω => m.X ω.2) S

/-- The first component of the mask. -/
def v (S : Set α) (i : α) : Ω × Ω → ℝ := m.two.cond (m.maskPast S) fun ω => ind (i ∉ m.X ω.1)

/-- The second component of the mask. -/
def β (S : Set α) (i : α) : Ω × Ω → ℝ := m.two.cond (m.maskPast S) fun ω => u (m.x S i ω.1)

/-- The term E y h(v). -/
def free (S : Set α) (i : α) : ℝ := m.two.ex fun ω => m.x S i ω.2 * binEntropy (m.v S i ω)

/-- The term E h(yv). -/
def joint (S : Set α) (i : α) : ℝ := m.two.ex fun ω => binEntropy (m.x S i ω.2 * m.v S i ω)

/-- The term A_i of Lemma 3.3. -/
def wide (S : Set α) (i : α) : ℝ :=
  m.two.ex fun ω => (1 - m.x S i ω.2) * J (1 - m.v S i ω) (m.β S i ω)

/-- The term D*_i of Lemma 3.3. -/
def plain (S : Set α) (i : α) : ℝ := m.two.ex fun ω => (1 - m.x S i ω.2) * j (m.v S i ω)

/-- The pairing term when the second row is D on the core. -/
def fixedTerm (D S : Set α) (i : α) : ℝ := m.ex fun ω =>
  J (m.cond (m.past (m.V \ D)) (fun ω => ind (i ∈ m.X ω)) ω)
    (m.cond (m.past (m.V \ D)) (fun ω => u (m.x (m.V \ D ∪ S) i ω)) ω)

/-- The term C_i of Section 3.3. -/
def crossTerm (S : Set α) (i : α) : ℝ := m.ex fun b => ind (i ∈ m.X b) * m.fixedTerm (m.X b) S i

/-- A quantity between C_i and D*_i which does not depend on the order. -/
def middle (i : α) : ℝ := m.ex fun b =>
  ind (i ∈ m.X b) * m.ex fun a => j (m.x (m.V \ m.X b) i a)

variable {m} {S S' D : Set α} {i : α}

/-- The classes of the mask are rectangles. This is the independence in Lemma 3.2. -/
theorem mask_class (S : Set α) (a b a' b' : Ω) :
    m.maskPast S (a, b) (a', b') ↔ m.past (S \ m.X b) a a' ∧ m.past S b b' := by
  have e : m.maskPast S (a, b) (a', b') ↔ ((m.lab a a' ∧ m.lab b b') ∧
      obs m.join₂ S (a, b) (a', b')) ∧ obs (fun ω => m.X ω.2) S (a, b) (a', b') := Iff.rfl
  have e' : m.past (S \ m.X b) a a' ∧ m.past S b b' ↔ (m.lab a a' ∧ obs m.X (S \ m.X b) a a') ∧
      (m.lab b b' ∧ obs m.X S b b') := Iff.rfl
  rw [e, e']
  simp only [obs_iff, join₂, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    refine ⟨⟨h₁, fun k hk => ?_⟩, h₂, h₄⟩
    have t := h₃ k hk.1
    have t' := h₄ k hk.1
    tauto
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨⟨h₁, h₃⟩, fun k hk => ?_⟩, h₄⟩
    have t := h₄ k hk
    by_cases hb : k ∈ m.X b
    · simp only [hb, t.mp hb, or_true]
    · have t' := h₂ k ⟨hk, hb⟩
      tauto

theorem v_eq (S : Set α) (i : α) (a b : Ω) : m.v S i (a, b) = m.x (S \ m.X b) i a := by
  have t := Space.cond_rectangle (m := m.toSpace) (m' := m.toSpace) (mask_class (m := m) S a b)
    (fun a => ind (i ∉ m.X a)) (fun _ => 1)
  simp only [mul_one, Space.cond_const] at t
  exact t

theorem β_eq (S : Set α) (i : α) (a b : Ω) :
    m.β S i (a, b) = m.cond (m.past (S \ m.X b)) (fun ω => u (m.x S i ω)) a := by
  have t := Space.cond_rectangle (m := m.toSpace) (m' := m.toSpace) (mask_class (m := m) S a b)
    (fun a => u (m.x S i a)) (fun _ => 1)
  simp only [mul_one, Space.cond_const] at t
  exact t

/-- A function of the second row through its past can be averaged against the predictor. -/
private theorem absent_weight {f : Ω → ℝ} (hf : Known (m.past S) f) (i : α) :
    (m.ex fun b => ind (i ∉ m.X b) * f b) = m.ex fun b => m.x S i b * f b := by
  have t := Space.ex_cond_mul (m := m.toSpace) hf fun ω => ind (i ∉ m.X ω)
  simp only [mul_comm (f _)] at t
  exact t.symm

private theorem present_weight {f : Ω → ℝ} (hf : Known (m.past S) f) (i : α) :
    (m.ex fun b => ind (i ∈ m.X b) * f b) = m.ex fun b => (1 - m.x S i b) * f b := by
  have e (b : Ω) : ind (i ∈ m.X b) * f b = f b - ind (i ∉ m.X b) * f b := by
    rw [ind_not]
    ring
  simp only [e, sub_mul, one_mul]
  rw [Space.ex_sub, Space.ex_sub, absent_weight hf]

private theorem seen_part {b b' : Ω} (h : m.past S b b') : S \ m.X b = S \ m.X b' := by
  ext k
  simp only [Set.mem_sdiff, and_congr_right_iff]
  exact fun hk => not_congr (obs_iff.mp h.2 k hk)

theorem free_eq (S : Set α) (i : α) :
    m.free S i = m.ex fun b => ind (i ∉ m.X b) * m.entLab (S \ m.X b) i := by
  have known : Known (m.past S) fun b => m.entLab (S \ m.X b) i := fun b b' h => by
    simp only [seen_part h]
  rw [absent_weight known, free, two, Space.ex_prod]
  refine Space.ex_congr fun b => ?_
  simp only [v_eq]
  exact Space.ex_mul _ _

theorem wide_eq (S : Set α) (i : α) :
    m.wide S i = m.ex fun b => ind (i ∈ m.X b) * m.ex fun a => J (1 - m.x (S \ m.X b) i a)
      (m.cond (m.past (S \ m.X b)) (fun ω => u (m.x S i ω)) a) := by
  have known : Known (m.past S) fun b => m.ex fun a => J (1 - m.x (S \ m.X b) i a)
      (m.cond (m.past (S \ m.X b)) (fun ω => u (m.x S i ω)) a) := fun b b' h => by
    simp only [seen_part h]
  rw [present_weight known, wide, two, Space.ex_prod]
  refine Space.ex_congr fun b => ?_
  simp only [v_eq, β_eq]
  exact Space.ex_mul _ _

theorem plain_eq (S : Set α) (i : α) :
    m.plain S i = m.ex fun b => ind (i ∈ m.X b) * m.ex fun a => j (m.x (S \ m.X b) i a) := by
  have known : Known (m.past S) fun b => m.ex fun a => j (m.x (S \ m.X b) i a) := fun b b' h => by
    simp only [seen_part h]
  rw [present_weight known, plain, two, Space.ex_prod]
  refine Space.ex_congr fun b => ?_
  simp only [v_eq]
  exact Space.ex_mul _ _

theorem present_eq (S : Set α) (i : α) (ω : Ω) :
    m.cond (m.past S) (fun ω => ind (i ∈ m.X ω)) ω = 1 - m.x S i ω := by
  rw [x, Space.cond_not, sub_sub_cancel]

/-- The first bound of Lemma 3.3, for a fixed second row. -/
theorem fixed_wide (hS : S ⊆ m.V) (D : Set α) (i : α) :
    m.fixedTerm D S i ≤ m.ex fun a => J (1 - m.x (S \ D) i a)
      (m.cond (m.past (S \ D)) (fun ω => u (m.x S i ω)) a) := by
  have sub : m.past (m.V \ D) ≤ m.past (S \ D) := past_mono (Set.sdiff_subset_sdiff_left hS)
  unfold fixedTerm
  rw [← Space.ex_cond (m.past (S \ D))]
  refine Space.ex_mono fun a => ?_
  have t := Space.jensen_pair (m := m.toSpace) (s := m.past (S \ D))
    (f := m.cond (m.past (m.V \ D)) fun ω => ind (i ∈ m.X ω))
    (g := m.cond (m.past (m.V \ D)) fun ω => u (m.x (m.V \ D ∪ S) i ω)) J_concave
    (fun ω => ⟨(Space.cond_mem (fun _ => ind_mem _) ω).1, (cond_error_mem _ _ i ω).1⟩) a
  refine t.trans ?_
  rw [Space.cond_cond sub, Space.cond_cond sub, present_eq]
  refine J_mono (sub_nonneg.mpr (x_mem _ i a).2) (cond_error_mem _ _ i a).1 ?_
  rw [← Space.cond_cond (m := m.toSpace) (past_mono (Set.sdiff_subset : S \ D ⊆ S))]
  refine Space.cond_mono (fun ω => ?_) a
  have t := Space.jensen (m := m.toSpace) (s := m.past S) (f := m.x (m.V \ D ∪ S) i) u_concave
    (fun _ => trivial) ω
  rwa [x, Space.cond_cond (past_mono Set.subset_union_right)] at t

/-- The step through the full information in the second bound of Lemma 3.3. -/
theorem fixed_middle (D S : Set α) (i : α) :
    m.fixedTerm D S i ≤ m.ex fun a => j (m.x (m.V \ D) i a) := by
  refine Space.ex_mono fun a => ?_
  rw [present_eq]
  refine J_mono (sub_nonneg.mpr (x_mem _ i a).2) (cond_error_mem _ _ i a).1 ?_
  have t := Space.jensen (m := m.toSpace) (s := m.past (m.V \ D)) (f := m.x (m.V \ D ∪ S) i)
    u_concave (fun _ => trivial) a
  rwa [x, Space.cond_cond (past_mono Set.subset_union_left)] at t

/-- Lemma 3.3. -/
theorem cross_le_wide (hS : S ⊆ m.V) (i : α) : m.crossTerm S i ≤ m.wide S i := by
  rw [wide_eq]
  exact Space.ex_mono fun b => mul_le_mul_of_nonneg_left (fixed_wide hS (m.X b) i) (ind_mem _).1

theorem cross_le_middle (S : Set α) (i : α) : m.crossTerm S i ≤ m.middle i :=
  Space.ex_mono fun b => mul_le_mul_of_nonneg_left (fixed_middle (m.X b) S i) (ind_mem _).1

theorem middle_le_plain (hS : S ⊆ m.V) (i : α) : m.middle i ≤ m.plain S i := by
  rw [plain_eq]
  refine Space.ex_mono fun b => mul_le_mul_of_nonneg_left ?_ (ind_mem _).1
  exact Space.coarser j_concave (past_mono (Set.sdiff_subset_sdiff_left hS)) fun a => x_mem _ i a

/-- Inequality (3.3). -/
theorem second_pairing {n : ℕ} {order : Fin n → α} (all : Set.range order = m.V) :
    m.H ⊥ - m.H m.lab ≤ ∑ k : Fin n,
      (m.free (seen order k) (order k) + m.crossTerm (seen order k) (order k)) := by
  have single (D : Set α) : m.H ⊥ - m.H m.lab ≤ ∑ k : Fin n,
      (ind (order k ∉ D) * m.entLab (seen order k \ D) (order k) +
        ind (order k ∈ D) * m.fixedTerm D (seen order k) (order k)) := by
    have c := chain (m := m) (order := order) D (Nat.zero_le n)
    simp only [Nat.zero_le, if_true, seen_zero, seen_end, all, Set.empty_sdiff, past_empty] at c
    have t := average_pairing (m := m) (S := m.V \ D) Set.sdiff_subset all
    rw [sum_add_distrib, c]
    have e : ∑ k : Fin n, ind (order k ∈ D) * m.fixedTerm D (seen order k) (order k) =
        ∑ k : Fin n, m.fixedTerm D (seen order k) (order k) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : order k ∈ D
      · rw [ind_pos h, one_mul]
      · have mem : order k ∈ m.V \ D ∪ seen order k := .inl ⟨all ▸ Set.mem_range_self k, h⟩
        unfold fixedTerm
        simp only [error_of_mem mem, J_zero_right, Space.ex_const, mul_zero]
    rw [e]
    change _ ≤ ∑ k : Fin n, m.fixedTerm D (seen order k) (order k) at t
    linarith only [t]
  have t := Space.ex_mono (m := m.toSpace) fun b => single (m.X b)
  rw [Space.ex_const, Space.ex_sum] at t
  refine t.trans_eq (sum_congr rfl fun k _ => ?_)
  rw [Space.ex_add, free_eq]
  rfl

theorem union_absent (S : Set α) (i : α) (ω : Ω × Ω) :
    m.two.cond (m.maskPast S) (fun ω => ind (i ∉ m.join₂ ω)) ω = m.x S i ω.2 * m.v S i ω := by
  obtain ⟨a, b⟩ := ω
  have t := Space.cond_rectangle (m := m.toSpace) (m' := m.toSpace) (mask_class (m := m) S a b)
    (fun a => ind (i ∉ m.X a)) (fun b => ind (i ∉ m.X b))
  have e (ω : Ω × Ω) : ind (i ∉ m.join₂ ω) = ind (i ∉ m.X ω.1) * ind (i ∉ m.X ω.2) := by
    by_cases h : i ∈ m.X ω.1 <;> by_cases h' : i ∈ m.X ω.2 <;> simp [ind, join₂, h, h']
  simp only [e]
  rw [v_eq, mul_comm]
  exact t

/-- Inequality (3.4), summed along the order. -/
theorem union_chain {n : ℕ} {order : Fin n → α} (all : Set.range order = m.V) :
    ∑ k : Fin n, m.joint (seen order k) (order k) ≤
      m.two.H (m.unionPast m.V) - m.two.H (m.lab.prod m.lab) := by
  have t := telescope (fun k => m.two.H (m.unionPast (seen order k))) (Nat.zero_le n)
  simp only [Nat.zero_le, if_true, seen_end, seen_zero, all, unionPast, obs_empty, inf_top_eq] at t
  rw [unionPast, ← t]
  refine sum_le_sum fun k _ => ?_
  rw [seen_succ, obs_insert, inf_left_comm, Space.H_bit]
  have c := Space.coarser (m := m.two) (s := m.maskPast (seen order k))
    (s' := m.unionPast (seen order k)) (f := fun ω => ind (order k ∉ m.join₂ ω))
    Real.strictConcave_binEntropy.concaveOn inf_le_left
    fun ω => Space.cond_mem (fun _ => ind_mem _) ω
  simp only [union_absent] at c
  exact c

end Rows
end Frequency344
