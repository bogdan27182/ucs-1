import Frequency344.Plane

/-! Lemma 3.1. Shift the coordinates in reverse reading order. The intervals
between the rows and their images are disjoint, and within every prefix the rows
left missing a coordinate are paired with rows containing it. -/

noncomputable section
namespace Frequency344
open Finset
open scoped Classical

section Basic
variable {α : Type*}

def UnionClosed (F : Finset (Set α)) : Prop :=
  ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F

/-- The coordinates read before position j. -/
def seen {n : ℕ} (order : Fin n → α) (j : ℕ) : Set α :=
  {x | ∃ i : Fin n, i.val < j ∧ order i = x}

theorem seen_zero {n : ℕ} (order : Fin n → α) : seen order 0 = ∅ := by
  ext x
  simp [seen]

theorem seen_end {n : ℕ} (order : Fin n → α) : seen order n = Set.range order := by
  ext x
  simp [seen]

end Basic

section Shift
variable {n : ℕ} {G : Finset (Finset (Fin n))}

/-- The rows which agree with w before i. -/
def block (G : Finset (Finset (Fin n))) (i : Fin n) (w : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  G.filter fun x => ∀ j < i, j ∈ x ↔ j ∈ w

/-- The state after the coordinates from k on have been shifted. -/
structure Shifted (G : Finset (Finset (Fin n))) (k : ℕ)
    (φ : Finset (Fin n) → Finset (Fin n)) : Prop where
  sub : ∀ x ∈ G, x ⊆ φ x
  low : ∀ x ∈ G, ∀ i : Fin n, i.val < k → i ∈ φ x → i ∈ x
  maximal : ∀ x ∈ G, ∀ y ∈ G, y ⊆ φ x → y ⊆ x
  stable : ∀ x ∈ G, ∀ y ∈ G, φ x ∪ y ∈ G.image φ
  paired : ∀ i : Fin n, k ≤ i.val → ∀ w,
    ((block G i w).filter fun x => i ∉ φ x).card ≤ ((block G i w).filter fun x => i ∈ x).card

/-- Add i unless the enlarged row is already present. -/
def move (H : Finset (Finset (Fin n))) (i : Fin n) (x : Finset (Fin n)) : Finset (Fin n) :=
  if insert i x ∈ H then x else insert i x

private theorem sub_move (H : Finset (Finset (Fin n))) (i : Fin n) (x : Finset (Fin n)) :
    x ⊆ move H i x := by
  unfold move
  split
  · exact Subset.rfl
  · exact subset_insert _ _

private theorem move_sub (H : Finset (Finset (Fin n))) (i : Fin n) (x : Finset (Fin n)) :
    move H i x ⊆ insert i x := by
  unfold move
  split
  · exact subset_insert _ _
  · exact Subset.rfl

private theorem insert_mem {H : Finset (Finset (Fin n))} {x : Finset (Fin n)} (hx : x ∈ H)
    (i : Fin n) : insert i x ∈ H.image (move H i) := by
  by_cases e : insert i x ∈ H
  · exact mem_image.mpr ⟨insert i x, e, by simp [move, e]⟩
  · exact mem_image.mpr ⟨x, hx, by simp [move, e]⟩

namespace Shifted
variable {k : ℕ} {φ : Finset (Fin n) → Finset (Fin n)}

theorem inj (s : Shifted G k φ) {x y : Finset (Fin n)} (hx : x ∈ G) (hy : y ∈ G)
    (he : φ x = φ y) : x = y :=
  Subset.antisymm (s.maximal y hy x hx (he ▸ s.sub x hx)) (s.maximal x hx y hy (he ▸ s.sub y hy))

private theorem step (s : Shifted G (k + 1) φ) {i : Fin n} (hi : i.val = k) :
    Shifted G k (move (G.image φ) i ∘ φ) := by
  refine ⟨fun x hx => (s.sub x hx).trans (sub_move _ _ _), ?_, ?_, ?_, ?_⟩
  · intro x hx j hj hm
    have ne : j ≠ i := by
      rintro rfl
      omega
    exact s.low x hx j (by omega) ((mem_insert.mp (move_sub _ _ _ hm)).resolve_left ne)
  · intro x hx y hy hsub
    apply s.maximal x hx y hy
    simp only [Function.comp_apply, move] at hsub
    split at hsub
    · exact hsub
    next ni =>
      by_contra hn
      obtain ⟨j, hj, hj'⟩ := not_subset.mp hn
      obtain rfl := (mem_insert.mp (hsub hj)).resolve_right hj'
      have eq : φ x ∪ y = insert j (φ x) :=
        Subset.antisymm (union_subset (subset_insert _ _) hsub)
          (insert_subset_iff.mpr ⟨mem_union_right _ hj, subset_union_left⟩)
      exact ni (eq ▸ s.stable x hx y hy)
  · intro x hx y hy
    have old := s.stable x hx y hy
    rw [← image_image]
    simp only [Function.comp_apply]
    by_cases e : insert i (φ x) ∈ G.image φ
    · obtain ⟨v, hv, ev⟩ := mem_image.mp e
      have present := s.stable v hv y hy
      rw [ev, insert_union] at present
      rw [move, if_pos e]
      exact mem_image.mpr ⟨_, old, by rw [move, if_pos present]⟩
    · rw [move, if_neg e, insert_union]
      exact insert_mem old i
  · intro j hj w
    rcases hj.eq_or_lt with he | hl
    · obtain rfl : j = i := Fin.ext (by omega)
      have missing {x : Finset (Fin n)} (h : j ∉ (move (G.image φ) j ∘ φ) x) :
          insert j (φ x) ∈ G.image φ ∧ j ∉ φ x := by
        simp only [Function.comp_apply, move] at h
        split at h
        next e => exact ⟨e, h⟩
        · exact absurd (mem_insert_self _ _) h
      calc
        _ ≤ (((block G j w).filter fun x => j ∈ x).image φ).card := by
          refine card_le_card_of_injOn (fun x => insert j (φ x)) ?_ ?_
          · intro x hx
            obtain ⟨hb, hm⟩ := mem_filter.mp hx
            obtain ⟨hg, hw⟩ := mem_filter.mp hb
            obtain ⟨e, _⟩ := missing hm
            obtain ⟨y, hy, ey⟩ := mem_image.mp e
            refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, ?_⟩, ?_⟩, ey⟩
            · intro l hl
              have hlk : l.val < k + 1 := by omega
              rw [← hw l hl]
              have hy' : l ∈ φ y ↔ l ∈ y := ⟨s.low y hy l hlk, fun h => s.sub y hy h⟩
              have hx' : l ∈ φ x ↔ l ∈ x := ⟨s.low x hg l hlk, fun h => s.sub x hg h⟩
              rw [← hy', ← hx', ey, mem_insert, or_iff_right hl.ne]
            · exact s.low y hy j (by omega) (ey ▸ mem_insert_self _ _)
          · intro x hx y hy he
            obtain ⟨hb, hm⟩ := mem_filter.mp hx
            obtain ⟨hb', hm'⟩ := mem_filter.mp hy
            apply s.inj (mem_filter.mp hb).1 (mem_filter.mp hb').1
            have t := congrArg (fun z => z.erase j) he
            simpa only [erase_insert (missing hm).2, erase_insert (missing hm').2] using t
        _ ≤ _ := card_image_le
    · refine (card_le_card ?_).trans (s.paired j hl w)
      intro x hx
      obtain ⟨hb, hm⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hb, fun h => hm (sub_move _ _ _ h)⟩

end Shifted

/-- Shifting all the coordinates in reverse reading order. -/
theorem exists_shift (hu : ∀ x ∈ G, ∀ y ∈ G, x ∪ y ∈ G) : ∃ φ, Shifted G 0 φ := by
  suffices ∀ m ≤ n, ∃ φ, Shifted G (n - m) φ by simpa using this n le_rfl
  intro m
  induction m with
  | zero =>
    refine fun _ => ⟨id, fun _ _ => Subset.rfl, fun _ _ _ _ h => h, fun _ _ _ _ h => h, ?_, ?_⟩
    · simpa using hu
    · intro i hi
      omega
  | succ m ih =>
    intro hm
    obtain ⟨φ, s⟩ := ih (by omega)
    have e : n - m = n - (m + 1) + 1 := by omega
    rw [e] at s
    exact ⟨_, s.step (i := ⟨n - (m + 1), by omega⟩) rfl⟩

/-- The product weights of the disjoint intervals have sum at most one. -/
theorem interval_weight {φ : Finset (Fin n) → Finset (Fin n)} (s : Shifted G 0 φ)
    {r : Fin n → ℝ} (h₀ : ∀ i, 0 ≤ r i) (h₁ : ∀ i, r i ≤ 1) :
    ∑ x ∈ G, ∏ i, ((if i ∈ φ x then r i else 0) + if i ∈ x then 0 else 1 - r i) ≤ 1 := by
  let W (z : Finset (Fin n)) : ℝ := (∏ i ∈ z, r i) * ∏ i ∈ univ \ z, (1 - r i)
  have nonneg (z) : 0 ≤ W z := mul_nonneg (prod_nonneg fun i _ => h₀ i)
    (prod_nonneg fun i _ => sub_nonneg.mpr (h₁ i))
  have total : ∑ z ∈ (univ : Finset (Fin n)).powerset, W z = 1 := by
    rw [← prod_add]
    simp
  have cell (x z : Finset (Fin n)) :
      (∏ i ∈ z, if i ∈ φ x then r i else 0) * ∏ i ∈ univ \ z, (if i ∈ x then 0 else 1 - r i) =
        if x ⊆ z ∧ z ⊆ φ x then W z else 0 := by
    split
    next h =>
      congr 1
      · exact prod_congr rfl fun i hi => if_pos (h.2 hi)
      · exact prod_congr rfl fun i hi => if_neg fun hx => (mem_sdiff.mp hi).2 (h.1 hx)
    next h =>
      rcases not_and_or.mp h with h | h
      · obtain ⟨i, hx, hz⟩ := not_subset.mp h
        exact mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hz⟩) (if_pos hx))
      · obtain ⟨i, hz, hx⟩ := not_subset.mp h
        exact mul_eq_zero_of_left (prod_eq_zero hz (if_neg hx)) _
  simp_rw [prod_add, cell]
  rw [sum_comm, ← total]
  apply sum_le_sum
  intro z _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_of_le_one_left (nonneg z)
  have one : (G.filter fun x => x ⊆ z ∧ z ⊆ φ x).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨gx, ax, bx⟩ := mem_filter.mp hx
    obtain ⟨gy, ay, by'⟩ := mem_filter.mp hy
    exact Subset.antisymm (s.maximal y gy x gx (ax.trans by')) (s.maximal x gx y gy (ay.trans bx))
  exact_mod_cast one

/-- The fraction of the rows in the block of w which miss i. -/
def share (G : Finset (Finset (Fin n))) (i : Fin n) (w : Finset (Fin n)) : ℝ :=
  (((block G i w).filter fun x => i ∉ x).card : ℝ) / (block G i w).card

private theorem block_share {i : Fin n} {w : Finset (Fin n)} (hw : w ∈ G) :
    ((block G i w).card : ℝ) * u (share G i w) =
      min (((block G i w).filter fun x => i ∉ x).card : ℝ)
        ((block G i w).filter fun x => i ∈ x).card := by
  have hp : (0 : ℝ) < (block G i w).card := by
    exact_mod_cast card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, fun _ _ => Iff.rfl⟩⟩
  have split : (((block G i w).filter fun x => i ∈ x).card : ℝ) +
      ((block G i w).filter fun x => i ∉ x).card = (block G i w).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := block G i w) (fun x => i ∈ x)
  unfold u share
  rw [mul_min_of_nonneg _ _ hp.le, mul_sub, mul_div_cancel₀ _ hp.ne']
  congr 1
  linarith only [split]

/-- At most a fraction u(q) of every block is left missing i. -/
theorem missing_le {φ : Finset (Fin n) → Finset (Fin n)} (s : Shifted G 0 φ) (i : Fin n) :
    ((G.filter fun x => i ∉ φ x).card : ℝ) ≤ ∑ x ∈ G, u (share G i x) := by
  let f (x : Finset (Fin n)) := x.filter (· < i)
  have same {x w : Finset (Fin n)} : f x = f w ↔ ∀ j < i, j ∈ x ↔ j ∈ w := by
    simp only [f, Finset.ext_iff, mem_filter]
    exact forall_congr' fun j => ⟨fun h hj => by simpa [hj] using h, fun h => by
      by_cases hj : j < i <;> simp [hj, h]⟩
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx),
    card_eq_sum_card_fiberwise (f := f) (t := G.image f)
      (fun x hx => mem_image_of_mem f (mem_filter.mp hx).1), Nat.cast_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  have fib : G.filter (fun x => f x = f w) = block G i w := filter_congr fun _ _ => same
  have const : ∀ x ∈ block G i w, u (share G i x) = u (share G i w) := by
    intro x hx
    have e : block G i x = block G i w := by
      refine filter_congr fun y _ => forall₂_congr fun j hj => ?_
      rw [(mem_filter.mp hx).2 j hj]
    unfold share
    rw [e]
  rw [fib, sum_congr rfl const, sum_const, nsmul_eq_mul, block_share hw, filter_comm, fib]
  apply le_min
  · exact_mod_cast card_le_card fun x hx => by
      obtain ⟨hb, hm⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hb, fun h => hm (s.sub x (mem_filter.mp hb).1 h)⟩
  · exact_mod_cast s.paired i (Nat.zero_le _) w

end Shift

/-- The average of f over the rows. -/
def rowAvg {β : Type*} (G : Finset β) (f : β → ℝ) : ℝ := (∑ x ∈ G, f x) / G.card

theorem rowAvg_nonneg {β : Type*} {G : Finset β} {f : β → ℝ} (h : ∀ x ∈ G, 0 ≤ f x) :
    0 ≤ rowAvg G f := div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

private theorem J_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    J a b = -(a * Real.log (a / (a + b))) - b * Real.log (1 - a / (a + b)) := by
  have ratio : b * (1 - (1 - a / (a + b))) = a * (1 - a / (a + b)) := by
    rcases (add_nonneg ha hb).eq_or_lt with he | hp
    · obtain rfl : a = 0 := by linarith only [ha, hb, he]
      obtain rfl : b = 0 := by linarith only [he]
      simp
    · field_simp
      ring
  simpa only [sub_sub_cancel] using J_eq ha hb ratio

private theorem share_mem {n : ℕ} (G : Finset (Finset (Fin n))) (i : Fin n) (w : Finset (Fin n)) :
    share G i w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact_mod_cast card_filter_le _ _

/-- Lemma 3.1 for rows read in the order of Fin n. -/
theorem pairing_rows {n : ℕ} {G : Finset (Finset (Fin n))} (hu : ∀ x ∈ G, ∀ y ∈ G, x ∪ y ∈ G)
    (hg : G.Nonempty) :
    Real.log G.card ≤ ∑ i, J (rowAvg G fun x => if i ∈ x then 1 else 0)
      (rowAvg G fun x => u (share G i x)) := by
  obtain ⟨φ, s⟩ := exists_shift hu
  set a : Fin n → ℝ := fun i => rowAvg G fun x => if i ∈ x then 1 else 0 with ha
  set b : Fin n → ℝ := fun i => rowAvg G fun x => u (share G i x) with hb
  let r (i : Fin n) : ℝ := a i / (a i + b i)
  let N : ℝ := G.card
  have hN : 0 < N := Nat.cast_pos.mpr (card_pos.mpr hg)
  have a₀ (i) : 0 ≤ a i := rowAvg_nonneg fun x _ => by split <;> norm_num
  have b₀ (i) : 0 ≤ b i := rowAvg_nonneg fun x _ => u_nonneg (share_mem G i x)
  have suma (i) : ∑ x ∈ G, (if i ∈ x then (1 : ℝ) else 0) = N * a i :=
    (mul_div_cancel₀ _ hN.ne').symm
  have sumb (i) : ∑ x ∈ G, (if i ∉ φ x then (1 : ℝ) else 0) ≤ N * b i := by
    rw [sum_boole, show N * b i = ∑ x ∈ G, u (share G i x) from mul_div_cancel₀ _ hN.ne']
    exact missing_le s i
  have r₀ (i) : 0 ≤ r i := div_nonneg (a₀ i) (add_nonneg (a₀ i) (b₀ i))
  have r₁ (i) : r i ≤ 1 := div_le_one_of_le₀ (by linarith only [b₀ i]) (add_nonneg (a₀ i) (b₀ i))
  have rpos {x} (hx : x ∈ G) {i} (hi : i ∈ x) : 0 < r i := by
    have t : 0 < N * a i := by
      rw [← suma]
      exact sum_pos' (fun y _ => by split <;> norm_num) ⟨x, hx, by simp [hi]⟩
    have t' := pos_of_mul_pos_right t hN.le
    exact div_pos t' (by linarith only [t', b₀ i])
  have rlt {x} (hx : x ∈ G) {i} (hi : i ∉ φ x) : 0 < 1 - r i := by
    have t : 0 < N * b i := (sumb i).trans_lt' <|
      sum_pos' (fun y _ => by split <;> norm_num) ⟨x, hx, by simp [hi]⟩
    have t' := pos_of_mul_pos_right t hN.le
    rw [sub_pos, div_lt_one (by linarith only [t', a₀ i])]
    linarith only [t']
  let w (x : Finset (Fin n)) (i : Fin n) : ℝ :=
    (if i ∈ φ x then r i else 0) + if i ∈ x then 0 else 1 - r i
  have factor {x} (hx : x ∈ G) (i) : 0 < w x i ∧ Real.log (w x i) =
      (if i ∈ x then 1 else 0) * Real.log (r i) + (if i ∉ φ x then 1 else 0) * Real.log (1 - r i) := by
    by_cases h : i ∈ x
    · have h' := s.sub x hx h
      simp [w, h, h', rpos hx h]
    · by_cases h' : i ∈ φ x
      · simp [w, h, h']
      · simp [w, h, h', rlt hx h']
  have gibbs {x} (hx : x ∈ G) : Real.log N + ∑ i, Real.log (w x i) ≤ N * ∏ i, w x i - 1 := by
    have hp : 0 < ∏ i, w x i := prod_pos fun i _ => (factor hx i).1
    rw [← Real.log_prod fun i _ => (factor hx i).1.ne', ← Real.log_mul hN.ne' hp.ne']
    exact Real.log_le_sub_one_of_pos (mul_pos hN hp)
  have total := sum_le_sum fun x hx => gibbs hx
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at total
  have weight := mul_le_mul_of_nonneg_left (interval_weight s r₀ r₁) hN.le
  have logs : -(N * ∑ i, J (a i) (b i)) ≤ ∑ x ∈ G, ∑ i, Real.log (w x i) := by
    rw [sum_congr rfl fun x hx => sum_congr rfl fun i _ => (factor hx i).2, sum_comm, mul_sum,
      ← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, suma, J_split (a₀ i) (b₀ i)]
    have t := mul_le_mul_of_nonpos_right (sumb i)
      (Real.log_nonpos (sub_nonneg.mpr (r₁ i)) (by linarith only [r₀ i]))
    linarith only [t]
  apply le_of_mul_le_mul_left _ hN
  linarith only [total, weight, logs]

section Family
variable {α : Type*}

/-- The conditional probability that a uniform row of G misses i, given that it
agrees with A on P. -/
def absence (G : Finset (Set α)) (P : Set α) (i : α) (A : Set α) : ℝ :=
  (((G.filter fun D => D ∩ P = A ∩ P).filter fun D => i ∉ D).card : ℝ) /
    (G.filter fun D => D ∩ P = A ∩ P).card

/-- Lemma 3.1. The coordinates are read in the given order, and the rows are
determined by the coordinates read. -/
theorem pairing {G : Finset (Set α)} (hu : UnionClosed G) (hg : G.Nonempty) {n : ℕ}
    (order : Fin n → α)
    (determined : ∀ A ∈ G, ∀ D ∈ G, A ∩ Set.range order = D ∩ Set.range order → A = D) :
    Real.log G.card ≤ ∑ i, J (rowAvg G fun A => if order i ∈ A then 1 else 0)
      (rowAvg G fun A => u (absence G (seen order i) (order i) A)) := by
  let f (A : Set α) : Finset (Fin n) := univ.filter fun i => order i ∈ A
  have memf (A : Set α) (i : Fin n) : i ∈ f A ↔ order i ∈ A := by simp [f]
  have agree (A D : Set α) (i : Fin n) :
      (∀ j < i, j ∈ f A ↔ j ∈ f D) ↔ A ∩ seen order i = D ∩ seen order i := by
    simp only [memf, Set.ext_iff, Set.mem_inter_iff, and_congr_left_iff]
    constructor
    · rintro h _ ⟨j, hj, rfl⟩
      exact h j hj
    · exact fun h j hj => h _ ⟨j, hj, rfl⟩
  have inj : Set.InjOn f G := by
    intro A hA D hD he
    apply determined A hA D hD
    ext x
    simp only [Set.mem_inter_iff, and_congr_left_iff]
    rintro ⟨i, rfl⟩
    rw [← memf, he, memf]
  have transfer (g : Finset (Fin n) → ℝ) : rowAvg (G.image f) g = rowAvg G (g ∘ f) := by
    unfold rowAvg
    rw [sum_image inj, card_image_of_injOn inj]
    rfl
  have fraction (A : Set α) (i : Fin n) :
      share (G.image f) i (f A) = absence G (seen order i) (order i) A := by
    have e : block (G.image f) i (f A) =
        (G.filter fun D => D ∩ seen order i = A ∩ seen order i).image f := by
      unfold block
      rw [filter_image]
      exact congrArg _ (filter_congr fun D _ => agree D A i)
    unfold share absence
    rw [e, filter_image, card_image_of_injOn (inj.mono fun D hD => ?_),
      card_image_of_injOn (inj.mono fun D hD => ?_)]
    · simp only [memf]
    · exact (mem_filter.mp hD).1
    · exact (mem_filter.mp (mem_filter.mp hD).1).1
  have closed : ∀ x ∈ G.image f, ∀ y ∈ G.image f, x ∪ y ∈ G.image f := by
    intro x hx y hy
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨A ∪ D, hu A hA D hD, ?_⟩
    ext i
    simp only [memf, mem_union, Set.mem_union]
  have t := pairing_rows closed (hg.image f)
  rw [card_image_of_injOn inj] at t
  refine t.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [transfer, transfer]
  congr 2
  · funext A
    simp only [Function.comp_apply, memf]
  · funext A
    simp only [Function.comp_apply, fraction]

end Family
end Frequency344
