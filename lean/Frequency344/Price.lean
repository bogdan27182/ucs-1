import Frequency344.Interpolation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Proposition 5.2: finitely many tests suffice for a price on one moment band.

The histories, the rounded predictor and the mask have finite laws. The paper
reduces an arbitrary conditional law to the vertices of two polytopes. Here the
same tests give a separating slope, which avoids extreme points. -/

noncomputable section
namespace Frequency344
open Finset

section Laws
variable {ι : Type*} [Fintype ι]

structure IsLaw (π : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ π i
  total : ∑ i, π i = 1

def mean (π f : ι → ℝ) : ℝ := ∑ i, π i * f i

theorem mean_mono {π f g : ι → ℝ} (hπ : IsLaw π) (h : ∀ i, f i ≤ g i) :
    mean π f ≤ mean π g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ.nonneg i)

theorem mean_const {π : ι → ℝ} (hπ : ∑ i, π i = 1) (a : ℝ) : mean π (fun _ => a) = a := by
  unfold mean
  rw [← sum_mul, hπ, one_mul]

theorem mean_add (π f g : ι → ℝ) : mean π (fun i => f i + g i) = mean π f + mean π g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (π f g : ι → ℝ) : mean π (fun i => f i - g i) = mean π f - mean π g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_smul (π f : ι → ℝ) (a : ℝ) : mean π (fun i => a * f i) = a * mean π f := by
  simp only [mean, mul_sum, mul_left_comm]

/-- Either there is nothing to the right of zero, or the steepest descent to the
right bounds the slope on the left. -/
private theorem slope (x f : ι → ℝ) (point : ∀ i, x i ≤ 0 → 0 ≤ f i)
    (pair : ∀ i j, x i < 0 → 0 < x j → 0 ≤ f i * x j - f j * x i) :
    ∃ m, 0 ≤ m ∧ ∀ i, -(m * x i) ≤ f i := by
  classical
  by_cases h : (univ.filter fun j => 0 < x j).Nonempty
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun j => -(f j) / x j) h
    have hxj : 0 < x j := (mem_filter.mp hj).2
    refine ⟨max 0 (-(f j) / x j), le_max_left _ _, fun i => ?_⟩
    rcases lt_trichotomy (x i) 0 with hi | hi | hi
    · rcases max_choice (0 : ℝ) (-(f j) / x j) with hm | hm <;> rw [hm]
      · simpa using point i hi.le
      · have hp := pair i j hi hxj
        have he : -(-(f j) / x j * x i) = f j * x i / x j := by ring
        rw [he, div_le_iff₀ hxj]
        linarith only [hp]
    · simpa [hi] using point i hi.le
    · have h₁ := hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      have h₂ := (div_le_iff₀ hi).mp (h₁.trans (le_max_right 0 (-(f j) / x j)))
      linarith only [h₂]
  · refine ⟨0, le_rfl, fun i => ?_⟩
    have hi : x i ≤ 0 := by
      by_contra! hc
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    simpa using point i hi

private theorem one_side {π x f : ι → ℝ} (hπ : IsLaw π) (hx : mean π x ≤ 0)
    (point : ∀ i, x i ≤ 0 → 0 ≤ f i)
    (pair : ∀ i j, x i < 0 → 0 < x j → 0 ≤ f i * x j - f j * x i) :
    0 ≤ mean π f := by
  obtain ⟨m, hm, h⟩ := slope x f point pair
  have h₁ := mean_mono hπ h
  have h₂ : mean π (fun i => -(m * x i)) = -m * mean π x := by
    rw [← mean_smul]
    simp only [neg_mul]
  have h₃ := mul_le_mul_of_nonneg_left hx hm
  rw [h₂] at h₁
  linarith only [h₁, h₃]

/-- The tests at single points and at pairs of mean t control every law. The
function P is bounded above on [0,t] by a line through each of its points, and
it is affine on [t,1]. -/
theorem law_test {π y l : ι → ℝ} {t : ℝ} {P : ℝ → ℝ} (hπ : IsLaw π)
    (grid : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (below : ∀ q, 0 ≤ q → q ≤ t →
      ∃ a b, P q = a + b * q ∧ ∀ z, 0 ≤ z → z ≤ t → P z ≤ a + b * z)
    (above : ∃ a b, ∀ z, t ≤ z → z ≤ 1 → P z = a + b * z)
    (point : ∀ i, 0 ≤ l i + P (y i))
    (pair : ∀ i j, y i < t → t < y j →
      0 ≤ l i * (y j - t) + l j * (t - y i) + (y j - y i) * P t) :
    0 ≤ mean π l + P (mean π y) := by
  have q₀ : 0 ≤ mean π y := by
    simpa [mean_const hπ.total] using mean_mono hπ (f := fun _ => 0) fun i => (grid i).1
  have q₁ : mean π y ≤ 1 := by
    simpa [mean_const hπ.total] using mean_mono hπ (g := fun _ => 1) fun i => (grid i).2
  have expand (a b : ℝ) : mean π (fun i => l i + (a + b * y i)) =
      mean π l + (a + b * mean π y) := by
    rw [mean_add, mean_add, mean_const hπ.total, mean_smul]
  rcases le_total (mean π y) t with hq | hq
  · obtain ⟨a, b, he, hb⟩ := below _ q₀ hq
    rw [he, ← expand]
    apply one_side (x := fun i => y i - t) hπ
    · rw [mean_sub, mean_const hπ.total]
      exact sub_nonpos.mpr hq
    · intro i hi
      linarith only [point i, hb (y i) (grid i).1 (sub_nonpos.mp hi)]
    · intro i j hi hj
      have hi' := sub_neg.mp hi
      have hj' := sub_pos.mp hj
      have ht := hb t ((grid i).1.trans hi'.le) le_rfl
      have hm := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (hi'.trans hj').le)
      linarith only [pair i j hi' hj', hm]
  · obtain ⟨a, b, ha⟩ := above
    rw [ha _ hq q₁, ← expand]
    apply one_side (x := fun i => t - y i) hπ
    · rw [mean_sub, mean_const hπ.total]
      exact sub_nonpos.mpr hq
    · intro i hi
      have h := point i
      rwa [ha _ (sub_nonpos.mp hi) (grid i).2] at h
    · intro i j hi hj
      have hi' := sub_neg.mp hi
      have hj' := sub_pos.mp hj
      have h := pair j i hj' hi'
      rw [ha t le_rfl (hi'.le.trans (grid i).2)] at h
      linarith only [h]

end Laws

/-- The interpolant with knots 0, 1/2, t and 1, as in the verification program. -/
def price (t p₀ p₁ p₂ p₃ x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then p₀ + 2 * x * (p₁ - p₀)
  else if x < t then p₁ + (x - 1 / 2) * (p₂ - p₁) / (t - 1 / 2)
  else p₂ + (x - t) * (p₃ - p₂) / (1 - t)

section Price
variable {t p₀ p₁ p₂ p₃ : ℝ}

theorem price_above (ht : 1 / 2 < t) :
    ∃ a b, ∀ z, t ≤ z → z ≤ 1 → price t p₀ p₁ p₂ p₃ z = a + b * z := by
  refine ⟨p₂ - t * ((p₃ - p₂) / (1 - t)), (p₃ - p₂) / (1 - t), fun z hz _ => ?_⟩
  rw [price, if_neg (by linarith only [ht, hz]), if_neg hz.not_gt]
  ring

/-- The slope condition is the one tested by the verification program. -/
theorem price_below (ht : 1 / 2 < t)
    (slopes : (p₂ - p₁) * (1 / 2) ≤ (p₁ - p₀) * (t - 1 / 2))
    (q : ℝ) (_ : 0 ≤ q) (hq : q ≤ t) :
    ∃ a b, price t p₀ p₁ p₂ p₃ q = a + b * q ∧
      ∀ z, 0 ≤ z → z ≤ t → price t p₀ p₁ p₂ p₃ z ≤ a + b * z := by
  have hd : 0 < t - 1 / 2 := sub_pos.mpr ht
  let k := (p₂ - p₁) / (t - 1 / 2)
  have hk : k ≤ 2 * (p₁ - p₀) := by
    apply (div_le_iff₀ hd).mpr
    linarith only [slopes]
  have right (z : ℝ) (h : ¬z ≤ 1 / 2) (hz : z ≤ t) :
      price t p₀ p₁ p₂ p₃ z = p₁ + k * (z - 1 / 2) := by
    rw [price, if_neg h]
    by_cases hlt : z < t
    · rw [if_pos hlt]
      ring
    · obtain rfl : z = t := le_antisymm hz (not_lt.mp hlt)
      rw [if_neg hlt, sub_self, zero_mul, zero_div, add_zero, div_mul_cancel₀ _ hd.ne']
      ring
  by_cases h : q ≤ 1 / 2
  · refine ⟨p₀, 2 * (p₁ - p₀), by rw [price, if_pos h]; ring, fun z _ hz => ?_⟩
    by_cases h' : z ≤ 1 / 2
    · rw [price, if_pos h']
      exact le_of_eq (by ring)
    · rw [right z h' hz]
      linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (not_le.mp h').le)]
  · refine ⟨p₁ - k / 2, k, by rw [right q h hq]; ring, fun z _ hz => ?_⟩
    by_cases h' : z ≤ 1 / 2
    · rw [price, if_pos h']
      linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h')]
    · rw [right z h' hz]
      exact le_of_eq (by ring)

end Price

/-- The data for one moment band [b₀, b₁]. The functions R and C are affine, and
Ψ is evaluated at the grid points for the rounded predictor. -/
structure Band (ι : Type*) where
  (y u top : ι → ℝ)
  (Ψ : ι → ℝ → ℝ → ℝ)
  (r₀ r₁ c₀ c₁ s t p₀ p₁ p₂ p₃ b₀ b₁ n₀ n₁ w₀ w₁ : ℝ)

namespace Band
variable {ι : Type*} [Fintype ι] (d : Band ι)

def R (b : ℝ) : ℝ := d.r₀ + d.r₁ * b
def C (b : ℝ) : ℝ := d.c₀ + d.c₁ * b
def P : ℝ → ℝ := price d.t d.p₀ d.p₁ d.p₂ d.p₃

/-- Inequality (5.6) at an endpoint b of the band. -/
def EndTest (π : ι → ℝ) (k D L b n w : ℝ) : Prop :=
  n * (mean π d.u - b) + w * (mean π d.y - d.s) ≤
    k + D * d.s - L * b - d.C b - d.R b * mean π d.top + d.P (mean π d.y)

/-- A plane below the averaged function of the mask, with both endpoint tests.
The first condition is (5.5). -/
def Accepts (π : ι → ℝ) : Prop :=
  ∃ k D L, 0 ≤ D ∧
    (∀ v β, 0 ≤ v → v ≤ 1 → 0 ≤ β → β ≤ min v (1 - v) →
      k + D * v - L * β ≤ mean π (fun i => d.Ψ i v β)) ∧
    d.EndTest π k D L d.b₀ d.n₀ d.w₀ ∧ d.EndTest π k D L d.b₁ d.n₁ d.w₁

open Classical in
def pointLaw (i : ι) : ι → ℝ := fun k => if k = i then 1 else 0

open Classical in
/-- The law on two grid points with mean t. -/
def pairLaw (i j : ι) : ι → ℝ := fun k =>
  (if k = i then (d.y j - d.t) / (d.y j - d.y i) else 0) +
  (if k = j then (d.t - d.y i) / (d.y j - d.y i) else 0)

/-- The finite collection of tests in Proposition 5.2. -/
structure Verified : Prop where
  grid : ∀ i, 0 ≤ d.y i ∧ d.y i ≤ 1
  knot : 1 / 2 < d.t
  slopes : (d.p₂ - d.p₁) * (1 / 2) ≤ (d.p₁ - d.p₀) * (d.t - 1 / 2)
  band : d.b₀ ≤ d.b₁
  order : d.n₁ ≤ d.n₀
  left : 0 ≤ d.w₀
  right : 0 ≤ d.w₁
  points : ∀ i, d.Accepts (pointLaw i)
  pairs : ∀ i j, d.y i < d.t → d.t < d.y j → d.Accepts (d.pairLaw i j)

theorem mean_point (i : ι) (f : ι → ℝ) : mean (pointLaw i) f = f i := by
  classical
  simp [mean, pointLaw]

theorem mean_pair (i j : ι) (f : ι → ℝ) : mean (d.pairLaw i j) f =
    (d.y j - d.t) / (d.y j - d.y i) * f i + (d.t - d.y i) / (d.y j - d.y i) * f j := by
  classical
  simp [mean, pairLaw, add_mul, sum_add_distrib]

variable {d} {κ : Type*} [Fintype κ]

/-- A conditional law of the mask with the two prescribed means. -/
structure Mask (χ v β : κ → ℝ) (m b : ℝ) : Prop where
  law : IsLaw χ
  unit : ∀ k, 0 ≤ v k ∧ v k ≤ 1
  error : ∀ k, 0 ≤ β k ∧ β k ≤ min (v k) (1 - v k)
  first : mean χ v = m
  second : mean χ β = b

/-- The affine part of the difference in (5.7). -/
private def rest (d : Band ι) (χ v β : κ → ℝ) (b n w : ℝ) (i : ι) : ℝ :=
  mean χ (fun k => d.Ψ i (v k) (β k)) - d.C b - d.R b * d.top i -
    n * (d.u i - b) - w * (d.y i - d.s)

private theorem mean_rest {π : ι → ℝ} (hπ : ∑ i, π i = 1) (χ v β : κ → ℝ) (b n w : ℝ) :
    mean π (rest d χ v β b n w) =
      mean π (fun i => mean χ fun k => d.Ψ i (v k) (β k)) - d.C b - d.R b * mean π d.top -
        n * (mean π d.u - b) - w * (mean π d.y - d.s) := by
  unfold rest
  rw [mean_sub, mean_sub, mean_sub, mean_sub, mean_const hπ, mean_smul, mean_smul, mean_smul,
    mean_sub, mean_sub, mean_const hπ, mean_const hπ]

private theorem swap (π : ι → ℝ) (χ : κ → ℝ) (f : ι → κ → ℝ) :
    mean π (fun i => mean χ (f i)) = mean χ (fun k => mean π fun i => f i k) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- One accepted law, after averaging the plane over the mask and interpolating
between the two ends of the band. -/
private theorem accepted {π : ι → ℝ} {χ v β : κ → ℝ} {m b a : ℝ}
    (hd : d.Verified) (hπ : ∑ i, π i = 1) (h : d.Accepts π)
    (hχ : Mask χ v β m b) (hm : d.s ≤ m)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b = (1 - a) * d.b₀ + a * d.b₁) :
    0 ≤ mean π (rest d χ v β b ((1 - a) * d.n₀ + a * d.n₁) ((1 - a) * d.w₀ + a * d.w₁)) +
      d.P (mean π d.y) := by
  obtain ⟨k, D, L, hD, plane, e₀, e₁⟩ := h
  have avg : k + D * m - L * b ≤ mean π (fun i => mean χ fun k => d.Ψ i (v k) (β k)) := by
    rw [swap]
    have h := mean_mono hχ.law fun j =>
      plane (v j) (β j) (hχ.unit j).1 (hχ.unit j).2 (hχ.error j).1 (hχ.error j).2
    rwa [mean_sub, mean_add, mean_const hχ.law.total, mean_smul, mean_smul,
      hχ.first, hχ.second] at h
  have hs := mul_le_mul_of_nonneg_left hm hD
  have i₀ := mul_le_mul_of_nonneg_left e₀ (sub_nonneg.mpr ha')
  have i₁ := mul_le_mul_of_nonneg_left e₁ ha
  have hn := endpoint_interpolation (mean π d.u) d.n₀ d.n₁ d.b₀ d.b₁ a ha ha' hd.order hd.band
  rw [mean_rest hπ]
  unfold R C at *
  subst hb
  linarith only [avg, hs, i₀, i₁, hn]

/-- Inequality (5.7) for every law on the grid. -/
theorem every_law {π : ι → ℝ} {χ v β : κ → ℝ} {m b a : ℝ}
    (hd : d.Verified) (hπ : IsLaw π) (hχ : Mask χ v β m b) (hm : d.s ≤ m)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : b = (1 - a) * d.b₀ + a * d.b₁) :
    ((1 - a) * d.n₀ + a * d.n₁) * (mean π d.u - b) +
        ((1 - a) * d.w₀ + a * d.w₁) * (mean π d.y - d.s) ≤
      mean π (fun i => mean χ fun k => d.Ψ i (v k) (β k)) - d.C b -
        d.R b * mean π d.top + d.P (mean π d.y) := by
  have h := law_test (l := rest d χ v β b ((1 - a) * d.n₀ + a * d.n₁)
      ((1 - a) * d.w₀ + a * d.w₁)) (P := d.P) hπ hd.grid
    (price_below hd.knot hd.slopes) (price_above hd.knot) ?_ ?_
  · rw [mean_rest hπ.total] at h
    linarith only [h]
  · intro i
    have total : ∑ k, pointLaw i k = 1 := by
      simpa [mean] using mean_point i fun _ => 1
    have hi := accepted hd total (hd.points i) hχ hm ha ha' hb
    rwa [mean_point, mean_point] at hi
  · intro i j hi hj
    have hp : 0 < d.y j - d.y i := sub_pos.mpr (hi.trans hj)
    have total : ∑ k, d.pairLaw i j k = 1 := by
      have h := d.mean_pair i j fun _ => 1
      simp only [mean, mul_one] at h
      rw [h]
      field_simp
      ring
    have center : mean (d.pairLaw i j) d.y = d.t := by
      rw [mean_pair]
      field_simp
      ring
    have h := mul_nonneg hp.le (accepted hd total (hd.pairs i j hi hj) hχ hm ha ha' hb)
    rw [center, mean_pair] at h
    have e (A B : ℝ) : (d.y j - d.y i) * ((d.y j - d.t) / (d.y j - d.y i) * A +
        (d.t - d.y i) / (d.y j - d.y i) * B + d.P d.t) =
        A * (d.y j - d.t) + B * (d.t - d.y i) + (d.y j - d.y i) * d.P d.t := by
      field_simp
    rwa [e] at h

/-- Proposition 5.2 after rounding. The index of μ runs over the histories of the
second row. At each history the predictor law π and the mask law χ enter as a
product, which is the conditional independence in Lemma 3.2. -/
theorem price_bound {Λ : Type*} [Fintype Λ] {μ : Λ → ℝ} {π : Λ → ι → ℝ}
    {χ v β : Λ → κ → ℝ} {m b : ℝ} (hd : d.Verified) (hμ : IsLaw μ)
    (hπ : ∀ a, IsLaw (π a)) (hχ : ∀ a, Mask (χ a) (v a) (β a) m b)
    (hm : d.s ≤ m) (lo : d.b₀ ≤ b) (hi : b ≤ d.b₁)
    (first : mean μ (fun a => mean (π a) d.y) = m)
    (error : mean μ (fun a => mean (π a) d.u) = b) :
    d.R b * mean μ (fun a => mean (π a) d.top) + d.C b -
        mean μ (fun a => mean (π a) fun i => mean (χ a) fun k => d.Ψ i (v a k) (β a k)) ≤
      mean μ (fun a => d.P (mean (π a) d.y)) := by
  obtain ⟨a, ha, ha', hb⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ b = (1 - a) * d.b₀ + a * d.b₁ := by
    rcases hd.band.eq_or_lt with he | hlt
    · exact ⟨0, le_rfl, zero_le_one, by linarith only [lo, hi, he]⟩
    · have hp := sub_pos.mpr hlt
      refine ⟨(b - d.b₀) / (d.b₁ - d.b₀), div_nonneg (sub_nonneg.mpr lo) hp.le,
        (div_le_one hp).mpr (by linarith only [hi]), ?_⟩
      field_simp
      ring
  have h := mean_mono hμ fun c => every_law hd (hπ c) (hχ c) hm ha ha' hb
  simp only [mean_add, mean_sub, mean_smul, mean_const hμ.total, first, error] at h
  have hw : 0 ≤ ((1 - a) * d.w₀ + a * d.w₁) * (m - d.s) :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') hd.left) (mul_nonneg ha hd.right))
      (sub_nonneg.mpr hm)
  linarith only [h, hw]

/-- The same bound for the predictor before rounding. The last two hypotheses
are the two parts of (5.4). -/
theorem price_bound_of_rounding {Λ : Type*} [Fintype Λ] {μ : Λ → ℝ} {π : Λ → ι → ℝ}
    {χ v β : Λ → κ → ℝ} {m b e Ψ₀ : ℝ} (hd : d.Verified) (hμ : IsLaw μ)
    (hπ : ∀ a, IsLaw (π a)) (hχ : ∀ a, Mask (χ a) (v a) (β a) m b)
    (hm : d.s ≤ m) (lo : d.b₀ ≤ b) (hi : b ≤ d.b₁)
    (first : mean μ (fun a => mean (π a) d.y) = m)
    (error : mean μ (fun a => mean (π a) d.u) = b) (hR : 0 ≤ d.R b)
    (entropy : e ≤ mean μ (fun a => mean (π a) d.top))
    (rounded : mean μ (fun a => mean (π a) fun i => mean (χ a) fun k =>
      d.Ψ i (v a k) (β a k)) ≤ Ψ₀) :
    d.R b * e + d.C b - Ψ₀ ≤ mean μ (fun a => d.P (mean (π a) d.y)) := by
  have h := price_bound hd hμ hπ hχ hm lo hi first error
  linarith only [h, rounded, mul_le_mul_of_nonneg_left entropy hR]

end Band
end Frequency344
