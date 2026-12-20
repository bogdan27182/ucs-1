import Frequency344.Clock
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-! The clocks of Section 4.3. Given the order of r independent uniform clocks,
the clock in position k has density r b(r - 1, k), where b is the Bernstein
polynomial. The stage of a coordinate is the rounded value of its clock. -/

noncomputable section
namespace Frequency344
open Finset Polynomial intervalIntegral
open scoped Classical

/-- The integral of a polynomial. -/
def area (a b : ℝ) (P : ℝ[X]) : ℝ := ∫ t in a..b, P.eval t

section Area
variable {a b : ℝ} {P Q : ℝ[X]}

private theorem integrable (P : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t => P.eval t) MeasureTheory.volume a b := P.continuous.intervalIntegrable a b

theorem area_add (P Q : ℝ[X]) : area a b (P + Q) = area a b P + area a b Q := by
  simp only [area, eval_add]
  exact integral_add (integrable P a b) (integrable Q a b)

theorem area_sub (P Q : ℝ[X]) : area a b (P - Q) = area a b P - area a b Q := by
  simp only [area, eval_sub]
  exact integral_sub (integrable P a b) (integrable Q a b)

theorem area_mul (k : ℝ) (P : ℝ[X]) : area a b (C k * P) = k * area a b P := by
  simp only [area, eval_mul, eval_C]
  exact integral_const_mul k _

theorem area_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) :
    area a b (∑ i ∈ s, P i) = ∑ i ∈ s, area a b (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [area]
  | insert i s h ih => rw [sum_insert h, sum_insert h, area_add, ih]

theorem area_split (c : ℝ) (P : ℝ[X]) : area a c P + area c b P = area a b P :=
  integral_add_adjacent_intervals (integrable P a c) (integrable P c b)

theorem area_derivative (P : ℝ[X]) : area a b (derivative P) = P.eval b - P.eval a :=
  integral_eq_sub_of_hasDerivAt (fun t _ => P.hasDerivAt t) (integrable _ a b)

theorem area_nonneg (h : a ≤ b) (hP : ∀ t ∈ Set.Icc a b, 0 ≤ P.eval t) : 0 ≤ area a b P :=
  integral_nonneg h hP

end Area

/-- The rounded clock of a coordinate of R. -/
inductive Stage where
  | late | early0 | half | early1
  deriving DecidableEq

instance : Fintype Stage := ⟨{.late, .early0, .half, .early1}, fun l => by cases l <;> decide⟩

def Stage.node : Stage → Node
  | .late => .late
  | .early0 => .early0
  | .half => .half
  | .early1 => .early1

theorem sum_stage (f : Stage → ℝ) : ∑ l, f l = f .late + f .early0 + f .half + f .early1 := by
  have e : (univ : Finset Stage) = {.late, .early0, .half, .early1} := rfl
  rw [e]
  simp [sum_insert, add_assoc]

/-- The average of P over the clocks which are rounded to the given stage. -/
def Stage.part (P : ℝ[X]) : Stage → ℝ
  | .late => area (1/5) 1 P
  | .early0 => area 0 (1/10) ((1 - C 10 * X) * P)
  | .half => area 0 (1/10) ((C 10 * X) * P) + area (1/10) (1/5) ((C 2 - C 10 * X) * P)
  | .early1 => area (1/10) (1/5) ((C 10 * X - 1) * P)

/-- The density of the clock in position k among r clocks. -/
def density (r k : ℕ) : ℝ[X] := C (r : ℝ) * bernsteinPolynomial ℝ (r - 1) k

/-- The probability of a stage given the position in the order. -/
def stageLaw (r k : ℕ) (l : Stage) : ℝ := l.part (density r k)

/-- The probability that k clocks lie below a uniform point of [0, 1/5]. -/
def cut (r k : ℕ) : ℝ := 5 * area 0 (1/5) (bernsteinPolynomial ℝ r k)

theorem bernstein_nonneg (n k : ℕ) {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval t := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.1 _))
    (pow_nonneg (sub_nonneg.mpr h.2) _)

theorem density_nonneg (r k : ℕ) {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (density r k).eval t := by
  rw [density, eval_mul, eval_C]
  exact mul_nonneg (Nat.cast_nonneg _) (bernstein_nonneg _ _ h)

theorem cut_nonneg (r k : ℕ) : 0 ≤ cut r k :=
  mul_nonneg (by norm_num) (area_nonneg (by norm_num) fun _ h =>
    bernstein_nonneg r k ⟨h.1, h.2.trans (by norm_num)⟩)

theorem stage_nonneg (r k : ℕ) (l : Stage) : 0 ≤ stageLaw r k l := by
  have weighted {a b : ℝ} {w : ℝ[X]} (hab : a ≤ b) (h₀ : 0 ≤ a) (h₁ : b ≤ 1)
      (hw : ∀ t ∈ Set.Icc a b, 0 ≤ w.eval t) : 0 ≤ area a b (w * density r k) :=
    area_nonneg hab fun t ht => by
      rw [eval_mul]
      exact mul_nonneg (hw t ht) (density_nonneg r k ⟨h₀.trans ht.1, ht.2.trans h₁⟩)
  cases l with
  | late =>
    exact area_nonneg (by norm_num) fun t ht => density_nonneg r k ⟨le_trans (by norm_num) ht.1, ht.2⟩
  | early0 =>
    refine weighted (by norm_num) le_rfl (by norm_num) fun t ht => ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    linarith only [ht.2]
  | half =>
    refine add_nonneg (weighted (by norm_num) le_rfl (by norm_num) fun t ht => ?_)
      (weighted (by norm_num) (by norm_num) (by norm_num) fun t ht => ?_)
    · simp only [eval_mul, eval_C, eval_X]
      linarith only [ht.1]
    · simp only [eval_sub, eval_mul, eval_C, eval_X]
      linarith only [ht.2]
  | early1 =>
    refine weighted (by norm_num) (by norm_num) (by norm_num) fun t ht => ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    linarith only [ht.1]

/-- The probability that at most k clocks lie below t. -/
def below (r k : ℕ) : ℝ[X] := ∑ l ∈ range (k + 1), bernsteinPolynomial ℝ r l

theorem below_derivative (r k : ℕ) : derivative (below r k) = -density r k := by
  unfold below density
  induction k with
  | zero =>
    rw [sum_range_one, bernsteinPolynomial.derivative_zero]
    simp
  | succ k ih =>
    rw [sum_range_succ, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    simp only [map_natCast]
    ring

theorem below_zero (r k : ℕ) : (below r k).eval 0 = 1 := by
  simp [below, eval_finsetSum, bernsteinPolynomial.eval_at_0]

theorem below_one {r k : ℕ} (h : k < r) : (below r k).eval 1 = 0 := by
  simp only [below, eval_finsetSum, bernsteinPolynomial.eval_at_1]
  refine sum_eq_zero fun l hl => if_neg ?_
  have := mem_range.mp hl
  omega

/-- Combine the weights of the four stages. -/
theorem stage_combine (P : ℝ[X]) (f₀ f₁ f₂ : ℝ) :
    f₀ * Stage.part P .early0 + f₁ * Stage.part P .half + f₂ * Stage.part P .early1 =
      area 0 (1/10) ((C f₀ * (1 - C 10 * X) + C f₁ * (C 10 * X)) * P) +
      area (1/10) (1/5) ((C f₁ * (C 2 - C 10 * X) + C f₂ * (C 10 * X - 1)) * P) := by
  simp only [Stage.part, add_mul, sub_mul, one_mul, mul_assoc, area_add, area_sub, area_mul]
  ring

private theorem same {P Q : ℝ[X]} (h : ∀ t, P.eval t = Q.eval t) : P = Q := Polynomial.funext h

theorem late_area {r k : ℕ} (h : k < r) (a : ℝ) : area a 1 (density r k) = (below r k).eval a := by
  have d := area_derivative (a := a) (b := 1) (-below r k)
  rw [derivative_neg, below_derivative, neg_neg, eval_neg, eval_neg, below_one h] at d
  linarith only [d]

theorem stage_total {r k : ℕ} (h : k < r) : ∑ l, stageLaw r k l = 1 := by
  have e := stage_combine (density r k) 1 1 1
  rw [same (P := (C (1 : ℝ) * (1 - C 10 * X) + C 1 * (C 10 * X)) * density r k) (Q := density r k)
      fun t => by simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]; ring,
    same (P := (C (1 : ℝ) * (C 2 - C 10 * X) + C 1 * (C 10 * X - 1)) * density r k)
      (Q := density r k)
      fun t => by simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]; ring,
    area_split] at e
  have t := late_area h 0
  rw [below_zero, ← area_split (1/5)] at t
  rw [sum_stage]
  simp only [stageLaw, one_mul] at e ⊢
  linarith only [e, t, show Stage.part (density r k) .late = area (1/5) 1 (density r k) from rfl]

/-- The mean of min(5T, 1) at position k. -/
theorem stage_first {r k : ℕ} (h : k < r) :
    stageLaw r k .late + 1 / 2 * stageLaw r k .half + stageLaw r k .early1 =
      ∑ l ∈ range (k + 1), cut r l := by
  have e := stage_combine (density r k) 0 (1 / 2) 1
  rw [same (P := (C (0 : ℝ) * (1 - C 10 * X) + C (1 / 2) * (C 10 * X)) * density r k)
      (Q := (C 5 * X) * density r k)
      fun t => by simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]; ring,
    same (P := (C (1 / 2 : ℝ) * (C 2 - C 10 * X) + C 1 * (C 10 * X - 1)) * density r k)
      (Q := (C 5 * X) * density r k)
      fun t => by simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]; ring,
    area_split] at e
  have parts := area_derivative (a := 0) (b := 1 / 5) (C (-5) * X * below r k)
  rw [show derivative (C (-5) * X * below r k) =
      (C 5 * X) * density r k - C 5 * below r k by
    rw [derivative_mul, derivative_C_mul, derivative_X, below_derivative]
    refine same fun t => ?_
    simp only [eval_mul, eval_add, eval_sub, eval_neg, eval_C, eval_X, eval_one]
    ring, area_sub, area_mul] at parts
  simp only [eval_mul, eval_C, eval_X] at parts
  have t := late_area h (1 / 5)
  have total : ∑ l ∈ range (k + 1), cut r l = 5 * area 0 (1 / 5) (below r k) := by
    simp only [cut]
    rw [← mul_sum, below, area_sum]
  rw [total]
  simp only [stageLaw] at e ⊢
  linarith only [e, parts, t, show Stage.part (density r k) .late = area (1/5) 1 (density r k) from rfl]

/-- The mean of 5(1 - T) on T < 1/5 at position k. -/
theorem stage_second {r k : ℕ} (h : k < r) :
    5 * stageLaw r k .early0 + 9 / 2 * stageLaw r k .half + 4 * stageLaw r k .early1 =
      ((r : ℝ) - k) * cut r k := by
  have e := stage_combine (density r k) 5 (9 / 2) 4
  rw [same (P := (C (5 : ℝ) * (1 - C 10 * X) + C (9 / 2) * (C 10 * X)) * density r k)
      (Q := C 5 * ((1 - X) * density r k))
      fun t => by simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]; ring,
    same (P := (C (9 / 2 : ℝ) * (C 2 - C 10 * X) + C 4 * (C 10 * X - 1)) * density r k)
      (Q := C 5 * ((1 - X) * density r k))
      fun t => by simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]; ring,
    area_split] at e
  have shift : (1 - X) * density r k = C ((r : ℝ) - k) * bernsteinPolynomial ℝ r k := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have hk : k ≤ q := by omega
    have pascal : ((q.choose k : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) =
        (((q + 1).choose k : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - k) := by
      rw [← Nat.cast_sub h.le]
      exact_mod_cast Nat.choose_mul_succ_eq q k
    refine same fun t => ?_
    simp only [density, bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub,
      eval_one, eval_C, Nat.add_sub_cancel]
    rw [show q + 1 - k = q - k + 1 by omega, pow_succ]
    linear_combination (t ^ k * (1 - t) ^ (q - k) * (1 - t)) * pascal
  rw [shift, area_mul, area_mul] at e
  simp only [stageLaw, cut]
  linarith only [e]

theorem cut_total (r : ℕ) : ∑ k ∈ range (r + 1), cut r k = 1 := by
  simp only [cut]
  rw [← mul_sum, ← area_sum, bernsteinPolynomial.sum]
  simp [area]

/-- The unconditional probabilities of Table 1. -/
def Stage.weight : Stage → ℝ
  | .late => 16 / 20
  | .early0 => 1 / 20
  | .half => 2 / 20
  | .early1 => 1 / 20

theorem part_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (l : Stage) :
    l.part (∑ i ∈ s, P i) = ∑ i ∈ s, l.part (P i) := by
  cases l <;> simp only [Stage.part, mul_sum, area_sum, sum_add_distrib]

theorem part_const (a : ℝ) (l : Stage) : l.part (C a) = a * l.weight := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := clock_integrals
  have e : l.part (C a * 1) = a * l.part 1 := by
    cases l <;> simp only [Stage.part, mul_left_comm _ (C a), area_mul, mul_add]
  rw [mul_one] at e
  rw [e]
  congr 1
  cases l
  · rw [Stage.weight, ← h₁]
    simp [Stage.part, area, lateMass]
  · rw [Stage.weight, ← h₂]
    simp [Stage.part, area, zeroMass]
  · rw [Stage.weight, ← h₃]
    simp [Stage.part, area, halfMass]
  · rw [Stage.weight, ← h₄]
    simp [Stage.part, area, oneMass]

theorem stage_mean (r : ℕ) (l : Stage) : ∑ k : Fin r, stageLaw r k l = r * l.weight := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  rw [Fin.sum_univ_eq_sum_range (fun k => stageLaw r k l)]
  simp only [stageLaw]
  rw [← part_sum, ← part_const]
  congr 1
  simp only [density]
  rw [← mul_sum]
  have t := bernsteinPolynomial.sum ℝ (r - 1)
  rw [Nat.sub_add_cancel hr] at t
  rw [t, mul_one]

end Frequency344
