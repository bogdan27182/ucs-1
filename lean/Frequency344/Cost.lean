import Frequency344.Suffix
import Frequency344.Masks
import Frequency344.Order

/-! Lemma 4.2, the cost inequality (4.1). The public outcome is an order of the
coordinates of R together with a stage for each of them. Given the order the
stages are drawn independently. Only the joint law of the order and the stage
of one coordinate enters, and this is the law given by independent clocks. -/

noncomputable section
namespace Frequency344
open Finset
open Real (binEntropy log)
open scoped Classical

/-! Averages over a uniform order. -/

section Permutations
variable {r : ℕ}

theorem sum_place (f : Equiv.Perm (Fin r) → Fin r → ℝ) (k l : Fin r)
    (h : ∀ π, f (π * Equiv.swap k l) k = f π l) : ∑ π, f π k = ∑ π, f π l := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap k l)) fun π => f π k]
  exact sum_congr rfl fun π _ => h π

theorem sum_position (φ : Fin r → ℝ) (k l : Fin r) :
    ∑ π : Equiv.Perm (Fin r), φ (π k) = ∑ π : Equiv.Perm (Fin r), φ (π l) :=
  sum_place (fun π k => φ (π k)) k l fun π => by simp

end Permutations

/-- The public outcomes: an order and the stages at its positions. -/
abbrev Public (r : ℕ) := Equiv.Perm (Fin r) × (Fin r → Stage)

/-- The law of the public outcome. -/
def Public.prob {r : ℕ} (a : Public r) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin r)) : ℝ))⁻¹ * ∏ k : Fin r, stageLaw r k (a.2 k)

section Law
variable {r : ℕ}

theorem Public.prob_nonneg (a : Public r) : 0 ≤ a.prob :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (prod_nonneg fun _ _ => stage_nonneg _ _ _)

/-- Average over the stages when only the stage at position k matters. -/
theorem stages_single (k : Fin r) (f : Stage → ℝ) :
    ∑ s : Fin r → Stage, (∏ i : Fin r, stageLaw r i (s i)) * f (s k) = ∑ l, stageLaw r k l * f l := by
  let g (i : Fin r) (l : Stage) : ℝ := stageLaw r i l * if i = k then f l else 1
  have e : ∏ i, ∑ l, g i l = ∑ s : Fin r → Stage, ∏ i, g i (s i) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have left : ∏ i, ∑ l, g i l = ∑ l, stageLaw r k l * f l := by
    rw [prod_eq_single k]
    · simp [g]
    · intro i _ hi
      simp only [g, if_neg hi, mul_one]
      exact stage_total i.isLt
    · simp
  rw [← left, e]
  refine sum_congr rfl fun s _ => ?_
  simp only [g, prod_mul_distrib]
  congr 1
  simp

theorem stages_total : ∑ s : Fin r → Stage, ∏ i : Fin r, stageLaw r i (s i) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun (i : Fin r) l => stageLaw r i l]
  exact prod_eq_one fun i _ => stage_total i.isLt

theorem public_order (f : Equiv.Perm (Fin r) → ℝ) :
    ∑ a : Public r, a.prob * f a.1 =
      (Fintype.card (Equiv.Perm (Fin r)) : ℝ)⁻¹ * ∑ π, f π := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [Public.prob]
  rw [← sum_mul, ← mul_sum, stages_total, mul_one]

theorem public_stage (k : Fin r) (f : Equiv.Perm (Fin r) → Stage → ℝ) :
    ∑ a : Public r, a.prob * f a.1 (a.2 k) =
      (Fintype.card (Equiv.Perm (Fin r)) : ℝ)⁻¹ * ∑ π, ∑ l, stageLaw r k l * f π l := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [Public.prob]
  rw [← stages_single, mul_sum]
  exact sum_congr rfl fun s _ => by ring

private theorem card_ne : (Fintype.card (Equiv.Perm (Fin r)) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem public_total : ∑ a : Public r, a.prob = 1 := by
  have t := public_order (r := r) fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul, card_univ] at t
  rw [t, inv_mul_cancel₀ card_ne]

/-- The stage of each coordinate has the probabilities of Table 1. -/
theorem public_weight (i : Fin r) (f : Stage → ℝ) :
    ∑ a : Public r, a.prob * f (a.2 (a.1.symm i)) = ∑ l, l.weight * f l := by
  have e (a : Public r) : a.prob * f (a.2 (a.1.symm i)) =
      ∑ k, a.prob * if a.1 k = i then f (a.2 k) else 0 := by
    rw [← mul_sum]
    congr 1
    rw [sum_eq_single (a.1.symm i)]
    · simp
    · intro k _ hk
      exact if_neg fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    · simp
  rw [sum_congr rfl fun a _ => e a, sum_comm]
  have inner (k : Fin r) : (∑ a : Public r, a.prob * if a.1 k = i then f (a.2 k) else 0) =
      (Fintype.card (Equiv.Perm (Fin r)) : ℝ)⁻¹ * ((∑ π : Equiv.Perm (Fin r), if π k = i then (1 : ℝ) else 0) *
        ∑ l, stageLaw r k l * f l) := by
    rw [public_stage k fun π l => if π k = i then f l else 0, sum_mul]
    congr 1
    refine sum_congr rfl fun π _ => ?_
    split <;> simp
  have count (k : Fin r) : (∑ π : Equiv.Perm (Fin r), if π k = i then (1 : ℝ) else 0) * r =
      Fintype.card (Equiv.Perm (Fin r)) := by
    have s : ∑ l : Fin r, ∑ π : Equiv.Perm (Fin r), (if π l = i then (1 : ℝ) else 0) =
        Fintype.card (Equiv.Perm (Fin r)) := by
      rw [sum_comm]
      have one (π : Equiv.Perm (Fin r)) : ∑ l, (if π l = i then (1 : ℝ) else 0) = 1 := by
        rw [Equiv.sum_comp π fun l => if l = i then (1 : ℝ) else 0]
        simp
      simp [one]
    rw [← s, sum_congr rfl fun l _ => sum_position (fun l => if l = i then (1 : ℝ) else 0) l k]
    simp [mul_comm]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have value (k : Fin r) : (Fintype.card (Equiv.Perm (Fin r)) : ℝ)⁻¹ *
      ((∑ π : Equiv.Perm (Fin r), if π k = i then (1 : ℝ) else 0) * ∑ l, stageLaw r k l * f l) =
      (r : ℝ)⁻¹ * ∑ l, stageLaw r k l * f l := by
    rw [← mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff card_ne, ← count k, inv_mul_eq_div, mul_div_cancel_right₀ _ hr]
  rw [sum_congr rfl fun k _ => (inner k).trans (value k), ← mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul, stage_mean, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

end Law

/-! The constants of Sections 4.1 and 4.3. -/

def lam : ℝ := 3102026 / 10000000
def del : ℝ := 1073871 / 10000000
def theta : ℝ := 462 / 1000

/-- The coefficients f, d, t*, ξ and ν at the stages of Table 1. -/
def Stage.f : Stage → ℝ
  | .late => del
  | .early0 => 0
  | .half => del / 2
  | .early1 => del

def Stage.d : Stage → ℝ
  | .late => 0
  | .early0 => 5 * del
  | .half => 9 / 2 * del
  | .early1 => 4 * del

def Stage.t : Stage → ℝ
  | .late => 0
  | .early0 => 1206 / 100000
  | .half => -161 / 100000
  | .early1 => -884 / 100000

def Stage.ξ : Stage → ℝ
  | .late => 0
  | .early0 => 20 / 100
  | .half => 8 / 100
  | .early1 => 0

def Stage.ν : Stage → ℝ
  | .late => 225 / 10000
  | _ => 0

namespace Rows
variable {Ω α : Type*} [Fintype Ω] (m : Rows Ω α)

/-- The quantity K⁰ without the term C_i, for the coefficient l of J_i. -/
def baseCost (l : ℝ) (S : Set α) (i : α) : ℝ :=
  (1 + c - theta - l) * m.entLab S i + l * m.pair S i + theta * m.free S i - m.joint S i

/-- The cost 𝒦_i of a coordinate of M. -/
def costM (S : Set α) (i : α) : ℝ := m.baseCost lam S i + theta * m.wide S i

/-- The cost 𝒦_i of a coordinate of R at the given stage. -/
def costR (l : Stage) (S : Set α) (i : α) : ℝ :=
  m.baseCost (lam - del) S i + (theta - l.ξ) * m.wide S i + l.ν * m.plain S i -
    l.f * m.excess S i - l.d * m.gain S i + l.t

variable {m} {r s : ℕ} {R : Fin r → α} {M : Fin s → α}

/-- First R in the order π, then M. -/
def orderOf (R : Fin r → α) (M : Fin s → α) (π : Equiv.Perm (Fin r)) : Fin (r + s) → α :=
  Fin.append (R ∘ π) M

theorem order_left (π : Equiv.Perm (Fin r)) (k : Fin r) :
    orderOf R M π (Fin.castAdd s k) = R (π k) := Fin.append_left _ _ _

theorem order_right (π : Equiv.Perm (Fin r)) (k : Fin s) :
    orderOf R M π (Fin.natAdd r k) = M k := Fin.append_right _ _ _

theorem order_range (π : Equiv.Perm (Fin r)) :
    Set.range (orderOf R M π) = Set.range R ∪ Set.range M := by
  ext a
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · exact .inl ⟨π k, (order_left π k).symm⟩
    · exact .inr ⟨k, (order_right π k).symm⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fin.castAdd s (π.symm k), by rw [order_left, Equiv.apply_symm_apply]⟩
    · exact ⟨Fin.natAdd r k, order_right π k⟩

/-- The symbols read before position k. -/
abbrev prefixOf (R : Fin r → α) (M : Fin s → α) (π : Equiv.Perm (Fin r)) (k : ℕ) : Set α :=
  seen (orderOf R M π) k

/-- Exchanging two positions from k on does not change the prefix of length k. -/
theorem prefix_swap (π : Equiv.Perm (Fin r)) {k l : Fin r} (h : l ≤ k) :
    prefixOf R M (π * Equiv.swap k l) l = prefixOf R M π l := by
  have e (j : Fin (r + s)) (hj : j.val < l.val) :
      orderOf R M (π * Equiv.swap k l) j = orderOf R M π j := by
    have hr : j.val < r := hj.trans l.isLt
    obtain ⟨j, rfl⟩ : ∃ j' : Fin r, j = Fin.castAdd s j' := ⟨⟨j.val, hr⟩, rfl⟩
    rw [order_left, order_left, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · intro h'
      have := congrArg Fin.val h'
      have := Fin.le_def.mp h
      simp only [Fin.val_castAdd] at *
      omega
    · intro h'
      have := congrArg Fin.val h'
      simp only [Fin.val_castAdd] at *
      omega
  ext a
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (e j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, e j hj⟩

/-- The sum of the costs for one public outcome. -/
def costSum (m : Rows Ω α) (R : Fin r → α) (M : Fin s → α) (a : Public r) : ℝ :=
  (∑ k : Fin r, m.costR (a.2 k) (prefixOf R M a.1 k) (R (a.1 k))) +
    ∑ k : Fin s, m.costM (prefixOf R M a.1 (r + k)) (M k)

/-- Inequality (4.2), for a fixed order. -/
theorem base_cost (all : Set.range R ∪ Set.range M = m.V) (π : Equiv.Perm (Fin r)) :
    (1 + c) * (m.H ⊥ - m.H m.lab) -
        (m.two.H (m.unionPast m.V) - m.two.H (m.lab.prod m.lab)) +
        del * m.slack (orderOf R M π) r ≤
      (∑ k : Fin r, (m.baseCost (lam - del) (prefixOf R M π k) (R (π k)) +
        theta * m.crossTerm (prefixOf R M π k) (R (π k)))) +
      ∑ k : Fin s, (m.baseCost lam (prefixOf R M π (r + k)) (M k) +
        theta * m.crossTerm (prefixOf R M π (r + k)) (M k)) := by
  have rng : Set.range (orderOf R M π) = m.V := (order_range π).trans all
  have e₁ := chain (m := m) (order := orderOf R M π) ∅ (Nat.zero_le (r + s))
  simp only [Set.mem_empty_iff_false, not_false_iff, ind_pos, one_mul, Set.sdiff_empty, Nat.zero_le,
    if_true, seen_end, seen_zero, rng, past_empty, past_full subset_rfl] at e₁
  have e₂ := first_pairing (m := m) rng
  have e₃ := second_pairing (m := m) rng
  have e₄ := union_chain (m := m) rng
  have e₅ : m.slack (orderOf R M π) r = ∑ k : Fin s,
      (m.pair (prefixOf R M π (r + k)) (M k) - m.entLab (prefixOf R M π (r + k)) (M k)) := by
    unfold slack
    rw [Fin.sum_univ_add, sum_eq_zero fun k _ => if_neg (by
      rw [Fin.val_castAdd]
      exact not_le.mpr k.isLt), zero_add]
    refine sum_congr rfl fun k _ => ?_
    rw [if_pos (by rw [Fin.val_natAdd]; exact Nat.le_add_right _ _), order_right, Fin.val_natAdd]
  simp only [Fin.sum_univ_add, order_left, order_right, Fin.val_castAdd, Fin.val_natAdd]
    at e₁ e₂ e₃ e₄
  rw [e₅]
  simp only [baseCost, sum_add_distrib, sum_sub_distrib, ← mul_sum] at e₁ e₂ e₃ e₄ ⊢
  have l₁ : 0 ≤ lam - del := by norm_num [lam, del]
  have l₂ : 0 ≤ theta := by norm_num [theta]
  linear_combination (lam - del) * e₂ + theta * e₃ + e₄ - (1 + c - theta - (lam - del)) * e₁

/-! Averaging the suffix estimate over the orders and the cuts. -/

private theorem sum_upto {φ : ℕ → ℝ} (k : Fin r) :
    ∑ l : Fin r, (if l.val ≤ k.val then φ l else 0) = ∑ l ∈ range (k.val + 1), φ l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ k.val then φ l else 0), ← sum_filter]
  refine sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range]
  have := k.isLt
  omega

private theorem count_from (k₀ : Fin r) (a : ℝ) :
    ∑ k : Fin r, (if k₀.val ≤ k.val then a else 0) = ((r : ℝ) - k₀) * a := by
  have t := telescope (fun k => (k : ℝ) * a) k₀.isLt.le
  simp only [Nat.cast_add, Nat.cast_one] at t
  rw [sub_mul, ← t]
  exact sum_congr rfl fun k _ => by congr 1; ring

/-- The suffix estimate at the cut k₀, summed over the orders of R. -/
private theorem summed_suffix (all : Set.range R ∪ Set.range M = m.V) (hp : ∀ i, m.prob i ≤ p)
    (k₀ : Fin r) :
    ∑ k : Fin r, (if k₀.val ≤ k.val then
        ∑ π, m.excess (prefixOf R M π k) (R (π k)) else 0) +
      ((r : ℝ) - k₀) * ∑ π, m.gain (prefixOf R M π k₀) (R (π k₀)) ≤
      ∑ π, m.slack (orderOf R M π) r := by
  have single (π : Equiv.Perm (Fin r)) : ∑ k : Fin r, (if k₀.val ≤ k.val then
      m.excess (prefixOf R M π k) (R (π k)) + m.gain (prefixOf R M π k₀) (R (π k)) else 0) ≤
      m.slack (orderOf R M π) r := by
    have t := suffix (m := m) (order := orderOf R M π) ((order_range π).trans all) hp k₀.isLt.le
      (Nat.le_add_right r s)
    rw [Fin.sum_univ_add] at t
    have z : ∑ k : Fin s, (if k₀.val ≤ (Fin.natAdd r k).val ∧ (Fin.natAdd r k).val < r then
        m.excess (seen (orderOf R M π) (Fin.natAdd r k)) (orderOf R M π (Fin.natAdd r k)) +
          m.gain (seen (orderOf R M π) k₀) (orderOf R M π (Fin.natAdd r k)) else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg fun h => by
        have := h.2
        rw [Fin.val_natAdd] at this
        omega
    rw [z, add_zero] at t
    refine (sum_congr rfl fun k _ => ?_).trans_le t
    simp only [Fin.val_castAdd, k.isLt, and_true, order_left]
  have t := sum_le_sum fun π (_ : π ∈ (univ : Finset (Equiv.Perm (Fin r)))) => single π
  refine le_trans (le_of_eq ?_) t
  rw [sum_comm, ← count_from, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k₀.val ≤ k.val
  · simp only [if_pos h]
    rw [sum_add_distrib]
    congr 1
    refine (sum_place (fun π k => m.gain (prefixOf R M π k₀) (R (π k))) k k₀ fun π => ?_).symm
    rw [prefix_swap π (Fin.le_def.mpr h)]
    simp
  · simp only [if_neg h, sum_const_zero, add_zero]

/-- Lemma 4.1, with the weights obtained from the clocks. -/
theorem averaged_suffix (all : Set.range R ∪ Set.range M = m.V) (hp : ∀ i, m.prob i ≤ p) :
    ∑ k : Fin r, ((∑ l ∈ range (k.val + 1), cut r l) *
        (∑ π, m.excess (prefixOf R M π k) (R (π k))) +
      ((r : ℝ) - k) * cut r k * ∑ π, m.gain (prefixOf R M π k) (R (π k))) ≤
      ∑ π, m.slack (orderOf R M π) r := by
  have last : 0 ≤ ∑ π, m.slack (orderOf R M π) r := by
    refine sum_nonneg fun π _ => ?_
    have t := suffix (m := m) (order := orderOf R M π) ((order_range π).trans all) hp le_rfl
      (Nat.le_add_right r s)
    refine le_trans (le_of_eq (sum_eq_zero fun k _ => if_neg fun h => ?_).symm) t
    omega
  have weights := cut_total r
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range] at weights
  have t := sum_le_sum fun k₀ (_ : k₀ ∈ (univ : Finset (Fin r))) =>
    mul_le_mul_of_nonneg_left (summed_suffix (m := m) all hp k₀) (cut_nonneg r k₀)
  rw [← sum_mul] at t
  have e : ∑ k₀ : Fin r, cut r k₀ * (∑ k : Fin r, (if k₀.val ≤ k.val then
        ∑ π, m.excess (prefixOf R M π k) (R (π k)) else 0) +
      ((r : ℝ) - k₀) * ∑ π, m.gain (prefixOf R M π k₀) (R (π k₀))) =
      ∑ k : Fin r, ((∑ l ∈ range (k.val + 1), cut r l) *
        (∑ π, m.excess (prefixOf R M π k) (R (π k))) +
      ((r : ℝ) - k) * cut r k * ∑ π, m.gain (prefixOf R M π k) (R (π k))) := by
    simp only [mul_add, sum_add_distrib, mul_sum (s := (univ : Finset (Fin r)))]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_upto, sum_mul]
      exact sum_congr rfl fun l _ => by split <;> simp
    · exact sum_congr rfl fun k _ => by ring
  rw [e] at t
  have w : (∑ k : Fin r, cut r k) = 1 - cut r r := by linarith only [weights]
  rw [w] at t
  linarith only [t, mul_nonneg (cut_nonneg r r) last]

/-! The corrections with mean zero. -/

private theorem zero_mean {g : Stage → ℝ} (h : ∑ l : Stage, l.weight * g l = 0) :
    ∑ k : Fin r, ∑ l, stageLaw r k l * g l = 0 := by
  rw [sum_comm]
  have e (l : Stage) : ∑ k : Fin r, stageLaw r k l * g l = r * (l.weight * g l) := by
    rw [← sum_mul, stage_mean, mul_assoc]
  rw [sum_congr rfl fun l _ => e l, ← mul_sum, h, mul_zero]

private theorem offsets_mean : ∑ l : Stage, l.weight * l.t = 0 := by
  rw [sum_stage]
  norm_num [Stage.weight, Stage.t]

private theorem exchange_mean : ∑ l : Stage, l.weight * (l.ν - l.ξ) = 0 := by
  rw [sum_stage]
  norm_num [Stage.weight, Stage.ν, Stage.ξ]

private theorem first_weight (k : Fin r) :
    ∑ l, stageLaw r k l * l.f = del * ∑ l ∈ range (k.val + 1), cut r l := by
  rw [sum_stage, ← stage_first k.isLt]
  simp only [Stage.f]
  ring

private theorem second_weight (k : Fin r) :
    ∑ l, stageLaw r k l * l.d = del * (((r : ℝ) - k) * cut r k) := by
  rw [sum_stage, ← stage_second k.isLt]
  simp only [Stage.d]
  ring

/-- The change of K⁰ at one position, after the order of C_i has been exchanged. -/
def change (m : Rows Ω α) (R : Fin r → α) (M : Fin s → α) (π : Equiv.Perm (Fin r)) (k : Fin r)
    (l : Stage) : ℝ :=
  (l.ν - l.ξ) * m.middle (R (π k)) - l.f * m.excess (prefixOf R M π k) (R (π k)) -
    l.d * m.gain (prefixOf R M π k) (R (π k)) + l.t

theorem prefix_core (all : Set.range R ∪ Set.range M = m.V) (π : Equiv.Perm (Fin r)) (k : ℕ) :
    prefixOf R M π k ⊆ m.V := by
  rintro _ ⟨j, _, rfl⟩
  exact ((order_range π).trans all) ▸ Set.mem_range_self j

/-- The two changes of Section 4.3 at a coordinate of R. -/
private theorem changed (l : Stage) {S : Set α} (hS : S ⊆ m.V) (i : α) :
    m.baseCost (lam - del) S i + theta * m.crossTerm S i + ((l.ν - l.ξ) * m.middle i -
      l.f * m.excess S i - l.d * m.gain S i + l.t) ≤ m.costR l S i := by
  have h₁ := cross_le_wide (m := m) hS i
  have h₂ := cross_le_middle (m := m) S i
  have h₃ := middle_le_plain (m := m) hS i
  have c₁ : 0 ≤ theta - l.ξ := by cases l <;> norm_num [theta, Stage.ξ]
  have c₂ : 0 ≤ l.ξ := by cases l <;> norm_num [Stage.ξ]
  have c₃ : 0 ≤ l.ν := by cases l <;> norm_num [Stage.ν]
  unfold costR
  linear_combination (theta - l.ξ) * h₁ + l.ξ * h₂ + l.ν * h₃

/-- The sum of the costs is at least the right side of (4.2), up to terms
whose average is not negative. -/
theorem cost_lower (all : Set.range R ∪ Set.range M = m.V) (a : Public r) :
    (1 + c) * (m.H ⊥ - m.H m.lab) -
        (m.two.H (m.unionPast m.V) - m.two.H (m.lab.prod m.lab)) +
        (del * m.slack (orderOf R M a.1) r + ∑ k, change m R M a.1 k (a.2 k)) ≤
      costSum m R M a := by
  have t := base_cost (m := m) all a.1
  have left := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin r))) =>
    changed (m := m) (a.2 k) (prefix_core all a.1 k) (R (a.1 k))
  have right := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin s))) =>
    mul_le_mul_of_nonneg_left (cross_le_wide (m := m) (prefix_core all a.1 (r + k)) (M k))
      (show (0 : ℝ) ≤ theta by norm_num [theta])
  rw [sum_add_distrib] at left
  unfold costSum costM
  change _ + ∑ k, change m R M a.1 k (a.2 k) ≤ _ at left
  simp only [sum_add_distrib (s := (univ : Finset (Fin s)))] at t ⊢
  linarith only [t, left, right]

/-- The terms left over in cost_lower have a nonnegative average. -/
theorem change_average (all : Set.range R ∪ Set.range M = m.V) (hp : ∀ i, m.prob i ≤ p) :
    0 ≤ ∑ a : Public r, a.prob * (del * m.slack (orderOf R M a.1) r +
      ∑ k, change m R M a.1 k (a.2 k)) := by
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)⁻¹
  have hN : 0 ≤ N := inv_nonneg.mpr (Nat.cast_nonneg _)
  have expand : ∑ a : Public r, a.prob * (del * m.slack (orderOf R M a.1) r +
      ∑ k, change m R M a.1 k (a.2 k)) = N * (del * ∑ π, m.slack (orderOf R M π) r +
      ∑ k : Fin r, ∑ π, ∑ l, stageLaw r k l * change m R M π k l) := by
    simp only [mul_add, sum_add_distrib, mul_sum (s := (univ : Finset (Fin r)))]
    congr 1
    · rw [public_order (fun π => del * m.slack (orderOf R M π) r), ← mul_sum]
    · rw [sum_comm]
      exact sum_congr rfl fun k _ => public_stage k fun π l => change m R M π k l
  have inner (k : Fin r) : ∑ π, ∑ l, stageLaw r k l * change m R M π k l =
      (∑ l, stageLaw r k l * (l.ν - l.ξ)) * (∑ π : Equiv.Perm (Fin r), m.middle (R (π k))) -
      del * ((∑ l ∈ range (k.val + 1), cut r l) *
        (∑ π, m.excess (prefixOf R M π k) (R (π k))) +
        ((r : ℝ) - k) * cut r k * ∑ π, m.gain (prefixOf R M π k) (R (π k))) +
      (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * ∑ l, stageLaw r k l * l.t := by
    have e (π : Equiv.Perm (Fin r)) : ∑ l, stageLaw r k l * change m R M π k l =
        (∑ l, stageLaw r k l * (l.ν - l.ξ)) * m.middle (R (π k)) -
        (∑ l, stageLaw r k l * l.f) * m.excess (prefixOf R M π k) (R (π k)) -
        (∑ l, stageLaw r k l * l.d) * m.gain (prefixOf R M π k) (R (π k)) +
        ∑ l, stageLaw r k l * l.t := by
      simp only [change, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl fun π _ => e π, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, first_weight, second_weight, sum_const, nsmul_eq_mul, card_univ]
    ring
  rw [expand]
  apply mul_nonneg hN
  rw [sum_congr rfl fun k _ => inner k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    zero_mean offsets_mean, mul_zero, add_zero]
  have mid : ∑ k : Fin r, (∑ l, stageLaw r k l * (l.ν - l.ξ)) *
      (∑ π : Equiv.Perm (Fin r), m.middle (R (π k))) = 0 := by
    rcases r.eq_zero_or_pos with h | h
    · subst h
      simp
    · rw [sum_congr rfl fun k _ => by rw [sum_position (fun i => m.middle (R i)) k ⟨0, h⟩], ← sum_mul,
        zero_mean exchange_mean, zero_mul]
  rw [mid]
  have d : 0 ≤ del := by norm_num [del]
  linarith only [mul_le_mul_of_nonneg_left (averaged_suffix (m := m) all hp) d]

/-- Lemma 4.2 before the substitution of A. -/
theorem average_cost (all : Set.range R ∪ Set.range M = m.V) (hp : ∀ i, m.prob i ≤ p) :
    (1 + c) * (m.H ⊥ - m.H m.lab) -
        (m.two.H (m.unionPast m.V) - m.two.H (m.lab.prod m.lab)) ≤
      ∑ a : Public r, a.prob * costSum m R M a := by
  have t := sum_le_sum fun a (_ : a ∈ (univ : Finset (Public r))) =>
    mul_le_mul_of_nonneg_left (cost_lower (m := m) all a) a.prob_nonneg
  simp only [mul_add (Public.prob _) (_ - _)] at t
  rw [sum_add_distrib, ← sum_mul, public_total, one_mul] at t
  linarith only [t, change_average (m := m) (R := R) (M := M) all hp]

/-! The quantities of Section 2.3. -/

variable (m) in
/-- The entropy H₀ of the row given the signal. -/
def rowH : ℝ := m.H ⊥ - m.H m.sig

variable (m) in
/-- The entropy H_Z of the union given the signals. -/
def unionH : ℝ := m.two.H (m.sig.prod m.sig ⊓ obs m.join₂ Set.univ) - m.two.H (m.sig.prod m.sig)

variable (m) in
/-- The entropy T of the tail given the core and the signal. -/
def tailH : ℝ := m.H ⊥ - m.H (m.sig ⊓ obs m.X m.V)

variable (m) in
/-- The entropy D_U of the label given the signal. -/
def labelH : ℝ := m.H m.lab - m.H m.sig

variable (m) in
/-- The quantity Δ. The first bracket is the entropy of the two labels and the second
is the entropy of the union on the tail, both given the union on the core. -/
def shiftH : ℝ :=
  (m.two.H (m.unionPast m.V) - m.two.H (m.sig.prod m.sig ⊓ obs m.join₂ m.V)) -
    (m.two.H (m.sig.prod m.sig ⊓ obs m.join₂ Set.univ) -
      m.two.H (m.sig.prod m.sig ⊓ obs m.join₂ m.V))

variable (m) in
/-- The correction A of (2.7). -/
def correctionA : ℝ := m.shiftH - (1 - c) * m.labelH - c * m.tailH

/-- The second identity in (2.8). -/
theorem union_identity : m.unionH =
    m.two.H (m.unionPast m.V) - m.two.H (m.lab.prod m.lab) + 2 * m.labelH - m.shiftH := by
  unfold unionH shiftH labelH two
  rw [Space.H_prod, Space.H_prod]
  ring

/-- The sum of c e_i - 𝒦_i for one public outcome. -/
def defect (m : Rows Ω α) (R : Fin r → α) (M : Fin s → α) (a : Public r) : ℝ :=
  (∑ k : Fin r, (c * m.ent (prefixOf R M a.1 k) (R (a.1 k)) -
      m.costR (a.2 k) (prefixOf R M a.1 k) (R (a.1 k)))) +
    ∑ k : Fin s, (c * m.ent (prefixOf R M a.1 (r + k)) (M k) -
      m.costM (prefixOf R M a.1 (r + k)) (M k))

/-- The entropies of the core coordinates have the same sum in every order. -/
theorem core_entropy (all : Set.range R ∪ Set.range M = m.V) (π : Equiv.Perm (Fin r)) :
    (∑ k : Fin r, m.ent (prefixOf R M π k) (R (π k))) +
      ∑ k : Fin s, m.ent (prefixOf R M π (r + k)) (M k) = m.rowH - m.tailH := by
  have t := chain_signal (m := m) (order := orderOf R M π)
  rw [(order_range π).trans all] at t
  simp only [Fin.sum_univ_add, order_left, order_right, Fin.val_castAdd, Fin.val_natAdd] at t
  rw [t, rowH, tailH]
  ring

/-- The cost inequality (4.1). -/
theorem cost (all : Set.range R ∪ Set.range M = m.V) (hp : ∀ i, m.prob i ≤ p) :
    ∑ a : Public r, a.prob * defect m R M a ≤ m.unionH - m.rowH + m.correctionA := by
  have e (a : Public r) : defect m R M a = c * (m.rowH - m.tailH) - costSum m R M a := by
    rw [← core_entropy (m := m) all a.1]
    unfold defect costSum
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  simp only [e, mul_sub (Public.prob _)]
  rw [sum_sub_distrib, ← sum_mul, public_total, one_mul, union_identity]
  have t := average_cost (m := m) (R := R) (M := M) all hp
  unfold correctionA rowH tailH labelH at *
  linear_combination t

end Rows
end Frequency344
