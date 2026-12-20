import Frequency344.Cost

/-! The rows of Section 2 for an actual union-closed family: the signal, the
shifts of the tail and the label. -/

noncomputable section
namespace Frequency344
open Finset
open Real (log)
open scoped Classical

section Shift
variable {α : Type*}

/-- Add i unless the enlarged set is already a member. -/
def lift (H : Finset (Set α)) (i : α) (A : Set α) : Set α := if insert i A ∈ H then A else insert i A

/-- Process the coordinates of the list one after another. -/
def shift : List α → Finset (Set α) → Set α → Set α
  | [], _, A => A
  | i :: l, H, A => shift l (H.image (lift H i)) (lift H i A)

variable {H : Finset (Set α)} {i j : α} {A D : Set α}

theorem lift_inj (H : Finset (Set α)) (i : α) : Set.InjOn (lift H i) H := by
  intro A hA D hD h
  unfold lift at h
  split at h
  next a =>
    split at h
    next => exact h
    next d => exact absurd (h ▸ hA) d
  next a =>
    split at h
    next d => exact absurd (h ▸ hD) a
    next d =>
      have ia : i ∉ A := fun k => a (by rwa [Set.insert_eq_of_mem k])
      have id : i ∉ D := fun k => d (by rwa [Set.insert_eq_of_mem k])
      ext x
      by_cases hx : x = i
      · simp only [hx, ia, id]
      · have t := Set.ext_iff.mp h x
        simpa only [Set.mem_insert_iff, hx, false_or] using t

theorem lift_other (h : j ≠ i) : j ∈ lift H i A ↔ j ∈ A := by
  unfold lift
  split
  · exact Iff.rfl
  · rw [Set.mem_insert_iff, or_iff_right h]

private theorem insert_image (hA : A ∈ H) (i : α) : insert i A ∈ H.image (lift H i) := by
  by_cases e : insert i A ∈ H
  · exact mem_image.mpr ⟨insert i A, e, by rw [lift, if_pos (by rwa [Set.insert_idem])]⟩
  · exact mem_image.mpr ⟨A, hA, by rw [lift, if_neg e]⟩

theorem lift_closed (hu : UnionClosed H) (i : α) : UnionClosed (H.image (lift H i)) := by
  intro A' hA' D' hD'
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨D, hD, rfl⟩ := mem_image.mp hD'
  have old := hu A hA D hD
  by_cases a : insert i A ∈ H
  · by_cases d : insert i D ∈ H
    · rw [lift, lift, if_pos a, if_pos d]
      refine mem_image.mpr ⟨_, old, ?_⟩
      rw [lift, if_pos]
      rw [← Set.insert_union]
      exact hu _ a _ hD
    · rw [lift, lift, if_pos a, if_neg d, Set.union_insert]
      exact insert_image old i
  · rw [lift, if_neg a]
    by_cases d : insert i D ∈ H
    · rw [lift, if_pos d, Set.insert_union]
      exact insert_image old i
    · rw [lift, if_neg d, Set.insert_union, Set.union_insert, Set.insert_idem]
      exact insert_image old i

theorem shift_inj (l : List α) (H : Finset (Set α)) : Set.InjOn (shift l H) H := by
  induction l generalizing H with
  | nil => exact fun _ _ _ _ h => h
  | cons i l ih =>
    intro A hA D hD h
    exact lift_inj H i hA hD (ih _ (mem_image_of_mem _ hA) (mem_image_of_mem _ hD) h)

theorem shift_closed (l : List α) {H : Finset (Set α)} (hu : UnionClosed H) :
    UnionClosed (H.image (shift l H)) := by
  induction l generalizing H with
  | nil =>
    have e : H.image (shift [] H) = H := by
      ext A
      simp [shift]
    rwa [e]
  | cons i l ih =>
    have t := ih (lift_closed hu i)
    rw [image_image] at t
    exact t

theorem shift_other (l : List α) (H : Finset (Set α)) (A : Set α) (h : j ∉ l) :
    j ∈ shift l H A ↔ j ∈ A := by
  induction l generalizing H A with
  | nil => exact Iff.rfl
  | cons i l ih =>
    rw [List.mem_cons, not_or] at h
    rw [shift, ih _ _ h.2, lift_other h.1]

end Shift

/-- A union-closed family, the activation probability t and the coordinates of the tail,
listed in the order of the shifts. The remaining coordinates form the core. -/
structure Setting (α : Type*) where
  G : Finset (Set α)
  t : ℝ
  tail : List α
  closed : UnionClosed G
  nonempty : G.Nonempty
  pos : 0 < t
  le_one : t ≤ 1

namespace Setting
variable {α : Type*} (z : Setting α)

/-- The family from which the row is drawn. It is {∅} for an inactive row. -/
def fam (e : Bool) : Finset (Set α) := if e then z.G else {∅}

theorem fam_true : z.fam true = z.G := rfl

theorem fam_false : z.fam false = {∅} := rfl

/-- The probability of the signal. -/
def weight (e : Bool) : ℝ := if e then z.t else 1 - z.t

/-- The signals and rows of positive probability. -/
def points : Finset (Bool × Set α) :=
  ((univ : Finset Bool) ×ˢ insert ∅ z.G).filter fun q => 0 < z.weight q.1 ∧ q.2 ∈ z.fam q.1

variable {z}

theorem mem_points {q : Bool × Set α} : q ∈ z.points ↔ 0 < z.weight q.1 ∧ q.2 ∈ z.fam q.1 := by
  simp only [points, mem_filter, mem_product, mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨_, h⟩
  unfold fam at h
  split at h
  · exact mem_insert_of_mem h
  · exact mem_insert.mpr (.inl (mem_singleton.mp h))

theorem fam_closed (e : Bool) : UnionClosed (z.fam e) := by
  cases e
  · intro A hA D hD
    rw [fam_false, mem_singleton] at *
    rw [hA, hD, Set.union_empty]
  · exact z.closed

theorem fam_card (e : Bool) : (0 : ℝ) < (z.fam e).card := by
  cases e
  · simp [fam_false]
  · exact Nat.cast_pos.mpr (card_pos.mpr z.nonempty)

private theorem weight_nonneg (e : Bool) : 0 ≤ z.weight e := by
  cases e
  · exact sub_nonneg.mpr z.le_one
  · exact z.pos.le

private theorem sum_points (f : Bool × Set α → ℝ) :
    ∑ q : z.points, z.weight q.1.1 / (z.fam q.1.1).card * f q.1 =
      z.t * ((∑ A ∈ z.G, f (true, A)) / z.G.card) + (1 - z.t) * f (false, ∅) := by
  rw [sum_coe_sort z.points fun q => z.weight q.1 / (z.fam q.1).card * f q]
  have e : ∑ q ∈ z.points, z.weight q.1 / (z.fam q.1).card * f q =
      ∑ e : Bool, ∑ A ∈ z.fam e, z.weight e / (z.fam e).card * f (e, A) := by
    rw [sum_sigma']
    refine sum_bij_ne_zero (fun q _ _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
    · intro q hq _
      exact mem_sigma.mpr ⟨mem_univ _, (mem_points.mp hq).2⟩
    · rintro ⟨a, A⟩ _ _ ⟨b, D⟩ _ _ h
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
      exact Prod.ext h₁ (eq_of_heq h₂)
    · rintro ⟨e, A⟩ h nz
      refine ⟨(e, A), mem_points.mpr ⟨(weight_nonneg e).lt_of_ne fun h₀ => nz ?_, (mem_sigma.mp h).2⟩,
        nz, rfl⟩
      simp only [← h₀, zero_div, zero_mul]
    · intro q _ _
      rfl
  rw [e, Fintype.sum_bool, fam_true, fam_false, sum_singleton, card_singleton, Nat.cast_one, div_one,
    ← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  rfl

/-- The label: the symbols missing on the tail after the shifts. -/
def label (q : Bool × Set α) : Set α := {x | x ∈ z.tail ∧ x ∉ shift z.tail (z.fam q.1) q.2}

variable (z) in
/-- The random row with its signal and label. -/
def rows : Rows z.points α where
  P q := z.weight q.1.1 / (z.fam q.1.1).card
  pos q := div_pos (mem_points.mp q.2).1 (fam_card _)
  total := by
    have t := sum_points (z := z) fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at t
    rw [t, div_self (Nat.cast_pos.mpr (card_pos.mpr z.nonempty)).ne']
    ring
  X q := q.1.2
  V := {x | x ∉ z.tail}
  sig := Setoid.ker fun q => q.1.1
  lab := (Setoid.ker fun q => q.1.1) ⊓ Setoid.ker fun q => label (z := z) q.1
  finer := inf_le_left
  even q q' h := by
    have h' : q.1.1 = q'.1.1 := h.1
    rw [h']
  separate := by
    rintro ⟨⟨e, A⟩, hA⟩ ⟨⟨e', D⟩, hD⟩ ⟨h₁, h₂⟩ h₃
    obtain rfl : e = e' := h₁
    have h₂' : label (z := z) (e, A) = label (z := z) (e, D) := h₂
    have eq : shift z.tail (z.fam e) A = shift z.tail (z.fam e) D := by
      ext x
      by_cases hx : x ∈ z.tail
      · have t := Set.ext_iff.mp h₂' x
        simp only [label, Set.mem_ofPred_eq, hx, true_and] at t
        exact not_iff_not.mp t
      · rw [shift_other _ _ _ hx, shift_other _ _ _ hx]
        have t := Set.ext_iff.mp h₃ x
        simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, hx, not_false_iff, and_true] using t
    obtain rfl := shift_inj _ _ (mem_points.mp hA).2 (mem_points.mp hD).2 eq
    rfl
  join := by
    rintro ⟨⟨e, A⟩, hA⟩ ⟨⟨e', D⟩, hD⟩ ⟨h₁, h₂⟩
    obtain rfl : e = e' := h₁
    have h₂' : label (z := z) (e, A) = label (z := z) (e, D) := h₂
    obtain ⟨C, hC, eC⟩ := mem_image.mp (shift_closed z.tail (fam_closed (z := z) e) _
      (mem_image_of_mem _ (mem_points.mp hA).2) _ (mem_image_of_mem _ (mem_points.mp hD).2))
    refine ⟨⟨(e, C), mem_points.mpr ⟨(mem_points.mp hA).1, hC⟩⟩, ⟨rfl, ?_⟩, ?_⟩
    · change label (z := z) (e, A) = label (z := z) (e, C)
      ext x
      have t := Set.ext_iff.mp h₂' x
      simp only [label, Set.mem_ofPred_eq] at t ⊢
      rw [eC, Set.mem_union]
      tauto
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_left_iff]
      intro hx
      rw [← shift_other z.tail (z.fam e) C hx, eC, Set.mem_union, Set.mem_union,
        shift_other _ _ _ hx, shift_other _ _ _ hx]

/-- Expectations of functions of the signal and the row. -/
theorem ex_rows (f : Bool × Set α → ℝ) : (z.rows.ex fun q => f q.1) =
    z.t * ((∑ A ∈ z.G, f (true, A)) / z.G.card) + (1 - z.t) * f (false, ∅) := sum_points f

private theorem card_ne : (z.G.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr z.nonempty)).ne'

theorem ex_signal (f : Bool → ℝ) : (z.rows.ex fun q => f q.1.1) =
    z.t * f true + (1 - z.t) * f false := by
  rw [ex_rows fun q => f q.1]
  simp only [sum_const, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ card_ne]

/-- The probability of a coordinate is t times its frequency. -/
theorem prob_rows (i : α) :
    z.rows.prob i = z.t * (((z.G.filter fun A => i ∈ A).card : ℝ) / z.G.card) := by
  have t := ex_rows (z := z) fun q => ind (i ∈ q.2)
  rw [Rows.prob]
  refine t.trans ?_
  simp [ind]

private theorem mass_signal (q : z.points) : z.rows.mass z.rows.sig q = z.weight q.1.1 := by
  have t := ex_signal (z := z) fun e => ind (q.1.1 = e)
  refine t.trans ?_
  cases q.1.1 <;> simp [ind, weight]

/-- The first identity in (2.2). -/
theorem row_entropy : z.rows.rowH = z.t * log z.G.card := by
  have point (q : z.points) : log (z.rows.mass z.rows.sig q) - log (z.rows.P q) =
      log (z.fam q.1.1).card := by
    rw [mass_signal]
    change _ - log (z.weight q.1.1 / (z.fam q.1.1).card) = _
    rw [Real.log_div (mem_points.mp q.2).1.ne' (fam_card _).ne', sub_sub_cancel]
  rw [Rows.rowH, Space.H_bot, Space.H, neg_sub_neg, ← Space.ex_sub, Space.ex_congr point,
    ex_signal fun e => log (z.fam e).card]
  simp [fam]

/-- The second part of (2.2). -/
theorem union_entropy : z.rows.unionH ≤ (2 * z.t - z.t ^ 2) * log z.G.card := by
  let N (e e' : Bool) : ℝ := if e || e' then z.G.card else 1
  have hG : (0 : ℝ) < z.G.card := Nat.cast_pos.mpr (card_pos.mpr z.nonempty)
  have t := Space.entropy_cap (m := z.rows.two) (fun ω => z.rows.join₂ ω ∩ Set.univ)
    (z.rows.sig.prod z.rows.sig) (N := fun ω => N ω.1.1.1 ω.2.1.1)
    (fun ω => by simp only [N]; split <;> [exact hG; exact one_pos])
    (fun ω ω' h => by
      have h₁ : ω.1.1.1 = ω'.1.1.1 := h.1
      have h₂ : ω.2.1.1 = ω'.2.1.1 := h.2
      simp only [h₁, h₂])
    (fun ω => by
      have mem : ∀ D ∈ (univ.filter fun ω' => (z.rows.sig.prod z.rows.sig) ω ω').image
          (fun ω => z.rows.join₂ ω ∩ Set.univ), D ∈ if ω.1.1.1 || ω.2.1.1 then z.G else {∅} := by
        intro D hD
        obtain ⟨ω', h, rfl⟩ := mem_image.mp hD
        have h₁ : ω.1.1.1 = ω'.1.1.1 := (mem_filter.mp h).2.1
        have h₂ : ω.2.1.1 = ω'.2.1.1 := (mem_filter.mp h).2.2
        rw [Set.inter_univ, h₁, h₂]
        have a := (mem_points.mp ω'.1.2).2
        have b := (mem_points.mp ω'.2.2).2
        change ω'.1.1.2 ∪ ω'.2.1.2 ∈ _
        cases e : ω'.1.1.1 <;> cases e' : ω'.2.1.1 <;> rw [e] at a <;> rw [e'] at b
        · have a' := mem_singleton.mp a
          have b' := mem_singleton.mp b
          rw [a', b', Set.union_empty]
          exact mem_singleton_self _
        · rw [mem_singleton.mp a, Set.empty_union]
          exact b
        · rw [mem_singleton.mp b, Set.union_empty]
          exact a
        · exact z.closed _ a _ b
      have c : (((univ.filter fun ω' => (z.rows.sig.prod z.rows.sig) ω ω').image
          (fun ω => z.rows.join₂ ω ∩ Set.univ)).card : ℝ) ≤
          ((if ω.1.1.1 || ω.2.1.1 then z.G else {∅} : Finset (Set α)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card mem)
      refine c.trans_eq ?_
      simp only [N]
      split <;> simp)
  have total : (z.rows.two.ex fun ω => log (N ω.1.1.1 ω.2.1.1)) =
      (2 * z.t - z.t ^ 2) * log z.G.card := by
    rw [Rows.two, Space.ex_prod]
    have inner (b : z.points) : (z.rows.ex fun a => log (N a.1.1 b.1.1)) =
        z.t * log (N true b.1.1) + (1 - z.t) * log (N false b.1.1) :=
      ex_signal fun e => log (N e b.1.1)
    refine (Space.ex_congr inner).trans ?_
    refine (ex_signal fun e => z.t * log (N true e) + (1 - z.t) * log (N false e)).trans ?_
    simp only [N, Bool.true_or, Bool.false_or, if_true, Bool.false_eq_true, if_false, Real.log_one]
    ring
  rw [total] at t
  rw [Rows.unionH, inf_comm]
  exact t

end Setting
end Frequency344
