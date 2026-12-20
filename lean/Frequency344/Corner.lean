import Frequency344.Price
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Lemma 6.2: the comparison on a rectangle follows from its four corners, and
averaging it over two independent copies of the predictor gives the score bound. -/

noncomputable section
namespace Frequency344
open Set Real

local notation "h" => binEntropy

/-- The tangent to h at z, evaluated at q. -/
def tangent (z q : ℝ) : ℝ := -(1 - q) * log (1 - z) - q * log z

/-- The convex function of Section 4.2. -/
def G (z q : ℝ) : ℝ := if q < z then tangent z q - h q else 0

theorem entropy_le_tangent {z q : ℝ} (hz : 0 < z) (hz' : z < 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    h q ≤ tangent z q := by
  have hw : 0 < 1 - z := sub_pos.mpr hz'
  have key {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) : a * log a⁻¹ ≤ -(a * log r) + r - a := by
    rcases ha.eq_or_lt with he | hp
    · rw [← he]
      simpa using hr.le
    have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hp)) ha
    rw [log_div hr.ne' hp.ne', mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at h₁
    rw [log_inv]
    linarith only [h₁]
  have h₁ := key hq hz
  have h₂ := key (sub_nonneg.mpr hq') hw
  unfold binEntropy tangent
  linarith only [h₁, h₂]

theorem tangent_self (q : ℝ) : tangent q q = h q := by
  unfold tangent binEntropy
  rw [log_inv, log_inv]
  ring

/-- The entropy with its left part replaced by the tangent at z. -/
def lifted (z q : ℝ) : ℝ := h q + G z q

private theorem lifted_le {z r q : ℝ} (hz : 0 < z) (hr : z ≤ r) (hr' : r < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : lifted z q ≤ tangent r q := by
  unfold lifted G
  split
  · next hlt =>
    have hz' := hr.trans_lt hr'
    have gibbs := entropy_le_tangent (hz.trans_le hr) hr' hz.le hz'.le
    rw [← tangent_self] at gibbs
    have h₁ := log_le_log hz hr
    have h₂ := log_le_log (sub_pos.mpr hr') (sub_le_sub_left hr 1)
    have h₃ := mul_nonneg (sub_nonneg.mpr hlt.le) (add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    unfold tangent at *
    linarith only [gibbs, h₃]
  · simpa using entropy_le_tangent (hz.trans_le hr) hr' hq hq'

theorem lifted_concave {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    ConcaveOn ℝ (Icc 0 1) (lifted z) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have line (r : ℝ) : tangent r (a * x + b * y) = a * tangent r x + b * tangent r y := by
    unfold tangent
    linear_combination log (1 - r) * hab
  have below {r : ℝ} (hr : z ≤ r) (hr' : r < 1) :
      a * lifted z x + b * lifted z y ≤ tangent r (a * x + b * y) := by
    rw [line]
    exact add_le_add (mul_le_mul_of_nonneg_left (lifted_le hz hr hr' hx.1 hx.2) ha)
      (mul_le_mul_of_nonneg_left (lifted_le hz hr hr' hy.1 hy.2) hb)
  by_cases hlt : a * x + b * y < z
  · have he : lifted z (a * x + b * y) = tangent z (a * x + b * y) := by
      rw [lifted, G, if_pos hlt]
      ring
    rw [he]
    exact below le_rfl hz'
  have he : lifted z (a * x + b * y) = h (a * x + b * y) := by
    rw [lifted, G, if_neg hlt, add_zero]
  have hle : a * x + b * y ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb, hab]
  rcases hle.eq_or_lt with h₁ | h₁
  · have top : lifted z 1 = 0 := by
      rw [lifted, G, if_neg hz'.not_gt, binEntropy_one, add_zero]
    have px := mul_nonneg ha (sub_nonneg.mpr hx.2)
    have py := mul_nonneg hb (sub_nonneg.mpr hy.2)
    have zero {c w : ℝ} (hc : c * (1 - w) = 0) : c * lifted z w = 0 := by
      rcases mul_eq_zero.mp hc with h₀ | h₀
      · rw [h₀, zero_mul]
      · rw [← sub_eq_zero.mp h₀, top, mul_zero]
    rw [zero (by linarith only [px, py, h₁, hab] : a * (1 - x) = 0),
      zero (by linarith only [px, py, h₁, hab] : b * (1 - y) = 0), h₁, top, add_zero]
  · rw [he, ← tangent_self]
    exact below (not_lt.mp hlt) h₁

/-- The parameters of (6.2). The letter κ stands for 3B − 1 + gc. The functions
a, A and C are the interpolated multipliers. -/
structure Comparison where
  (P a A C : ℝ → ℝ)
  (κ g d o s lo hi q₀ z : ℝ)

/-- A template acts linearly on the law of two independent bits. -/
def template (l : Fin 4 → ℝ) (x y : ℝ) : ℝ :=
  l 0 * (x * y) + l 1 * (x * (1 - y)) + l 2 * ((1 - x) * y) + l 3 * ((1 - x) * (1 - y))

namespace Comparison
variable (c : Comparison)

def D (x : ℝ) : ℝ := c.κ * h x - c.g * (c.P x - c.d * G c.o x)

def J (x y : ℝ) : ℝ := c.a x * (y - c.s) + c.A x * (h y - c.lo) + c.C x * (c.hi - h y)

/-- The left side of (6.2) minus the right side, for a score L at (x,y). -/
def gap (L x y : ℝ) : ℝ :=
  2 * L + c.D x + c.D y - 2 * c.z - 2 * c.q₀ * ((x - c.s) * (y - c.s)) - c.J x y - c.J y x

structure Valid : Prop where
  g : 0 ≤ c.g
  d : 0 ≤ c.d
  o : 0 < c.o ∧ c.o < 1
  q₀ : 0 ≤ c.q₀
  a : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ c.a x
  A : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ c.A x ∧ c.A x ≤ c.κ - c.g * c.d
  C : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ c.C x

/-- The price and the multipliers are affine on one grid cell. -/
structure Cell (u v : ℝ) : Prop where
  left : 0 ≤ u
  right : v ≤ 1
  affine : ∀ f ∈ [c.P, c.a, c.A, c.C], ∃ m k : ℝ, ∀ x ∈ Icc u v, f x = m + k * x

variable {c}

private theorem concave_left {u v y : ℝ} (hc : c.Valid) (hu : c.Cell u v)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (l : Fin 4 → ℝ) :
    ConcaveOn ℝ (Icc u v) fun x => c.gap (template l x y) x y := by
  obtain ⟨m₁, k₁, e₁⟩ := hu.affine c.P (by simp)
  obtain ⟨m₂, k₂, e₂⟩ := hu.affine c.a (by simp)
  obtain ⟨m₃, k₃, e₃⟩ := hu.affine c.A (by simp)
  obtain ⟨m₄, k₄, e₄⟩ := hu.affine c.C (by simp)
  have sub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.left hu.right
  -- The term C_y h(x) also occurs here. Its coefficient is nonnegative.
  have hk : 0 ≤ c.κ - c.g * c.d - c.A y + c.C y := by
    linarith only [(hc.A y hy hy').2, hc.C y hy hy']
  have f₁ := (strictConcave_binEntropy.concaveOn.subset sub (convex_Icc u v)).smul hk
  have f₂ := ((lifted_concave hc.o.1 hc.o.2).subset sub (convex_Icc u v)).smul
    (mul_nonneg hc.g hc.d)
  refine ⟨convex_Icc u v, fun x hx w hw p q hp hq hpq => ?_⟩
  have hm := (convex_Icc u v) hx hw hp hq hpq
  have i₁ := f₁.2 hx hw hp hq hpq
  have i₂ := f₂.2 hx hw hp hq hpq
  simp only [smul_eq_mul] at hm i₁ i₂ ⊢
  have hq' : q = 1 - p := by linarith only [hpq]
  subst hq'
  unfold gap D J template
  unfold lifted at i₂
  rw [e₁ _ hx, e₁ _ hw, e₁ _ hm, e₂ _ hx, e₂ _ hw, e₂ _ hm, e₃ _ hx, e₃ _ hw, e₃ _ hm,
    e₄ _ hx, e₄ _ hw, e₄ _ hm]
  linarith only [i₁, i₂]

private theorem gap_symm (l : Fin 4 → ℝ) (x y : ℝ) :
    c.gap (template l x y) x y = c.gap (template ![l 0, l 2, l 1, l 3] y x) y x := by
  have : template l x y = template ![l 0, l 2, l 1, l 3] y x := by
    simp [template]
    ring
  rw [this]
  unfold gap
  ring

/-- Inequality (6.2) on a rectangle follows from its four corners. -/
theorem rectangle {u v u' v' x y : ℝ} (hc : c.Valid) (hu : c.Cell u v) (hv : c.Cell u' v')
    (l : Fin 4 → ℝ) (hx : x ∈ Icc u v) (hy : y ∈ Icc u' v')
    (corners : ∀ p ∈ [u, v], ∀ q ∈ [u', v'], 0 ≤ c.gap (template l p q) p q) :
    0 ≤ c.gap (template l x y) x y := by
  have huv := hx.1.trans hx.2
  have huv' := hy.1.trans hy.2
  have edge (q : ℝ) (hq : q ∈ [u', v']) : 0 ≤ c.gap (template l x q) x q := by
    have hq' : 0 ≤ q ∧ q ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨hv.left, huv'.trans hv.right⟩
      · exact ⟨hv.left.trans huv', hv.right⟩
    exact (le_min (corners u (by simp) q hq) (corners v (by simp) q hq)).trans
      ((concave_left hc hu hq'.1 hq'.2 l).min_le_of_mem_Icc
        (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) hx)
  have hf := concave_left hc hv (hu.left.trans hx.1) (hx.2.trans hu.right) ![l 0, l 2, l 1, l 3]
  have h₀ := edge u' (by simp)
  have h₁ := edge v' (by simp)
  rw [gap_symm] at h₀ h₁ ⊢
  exact (le_min h₀ h₁).trans
    (hf.min_le_of_mem_Icc (left_mem_Icc.mpr huv') (right_mem_Icc.mpr huv') hy)

private theorem mean_mul {Λ : Type*} [Fintype Λ] (μ f : Λ → ℝ) (k : ℝ) :
    mean μ (fun i => f i * k) = mean μ f * k := by
  simp only [mean, Finset.sum_mul, mul_assoc]

private theorem mean_nonneg {Λ : Type*} [Fintype Λ] {μ f : Λ → ℝ} (hμ : IsLaw μ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ mean μ f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hμ.nonneg i) (hf i)

/-- Averaging (6.2) over two independent copies of the predictor. The function L
selects the template of the rectangle containing the pair. -/
theorem average {Λ : Type*} [Fintype Λ] {μ Q : Λ → ℝ} {L : ℝ → ℝ → ℝ} {m e : ℝ}
    (hc : c.Valid) (hμ : IsLaw μ) (range : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    (first : mean μ Q = m) (entropy : mean μ (fun i => h (Q i)) = e)
    (hm : c.s ≤ m) (lo : c.lo ≤ e) (hi : e ≤ c.hi)
    (all : ∀ i j, 0 ≤ c.gap (L (Q i) (Q j)) (Q i) (Q j)) :
    c.z ≤ mean μ (fun i => mean μ fun j => L (Q i) (Q j)) + c.κ * e -
      c.g * mean μ (fun i => c.P (Q i) - c.d * G c.o (Q i)) := by
  have hD : mean μ (fun i => c.D (Q i)) =
      c.κ * e - c.g * mean μ (fun i => c.P (Q i) - c.d * G c.o (Q i)) := by
    unfold D
    rw [mean_sub, mean_smul, mean_smul, entropy]
  have hJ : 0 ≤ mean μ (fun i => mean μ fun j => c.J (Q i) (Q j)) := by
    refine mean_nonneg hμ fun i => ?_
    unfold J
    rw [mean_add, mean_add, mean_smul, mean_smul, mean_smul, mean_sub, mean_sub, mean_sub,
      mean_const hμ.total, mean_const hμ.total, mean_const hμ.total, first, entropy]
    have hr := range i
    exact add_nonneg (add_nonneg (mul_nonneg (hc.a _ hr.1 hr.2) (sub_nonneg.mpr hm))
      (mul_nonneg (hc.A _ hr.1 hr.2).1 (sub_nonneg.mpr lo)))
      (mul_nonneg (hc.C _ hr.1 hr.2) (sub_nonneg.mpr hi))
  have hJ' : mean μ (fun i => mean μ fun j => c.J (Q j) (Q i)) =
      mean μ (fun i => mean μ fun j => c.J (Q i) (Q j)) := by
    simp only [mean, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hq : mean μ (fun i => (Q i - c.s) * (m - c.s)) = (m - c.s) ^ 2 := by
    rw [mean_mul, mean_sub, mean_const hμ.total, first]
    ring
  have hsq := mul_nonneg hc.q₀ (sq_nonneg (m - c.s))
  have total := mean_nonneg hμ fun i => mean_nonneg hμ (all i)
  simp only [gap, mean_sub, mean_add, mean_smul, mean_const hμ.total, hD, hJ', first] at total
  rw [hq] at total
  rw [mean_sub, mean_smul]
  linarith only [total, hJ, hsq]

/-- Lemma 6.2. The score bound is the conclusion of Lemma 6.1, and the cost bound
is (5.1), the conclusion of Proposition 5.2. -/
theorem score_bound {Λ : Type*} [Fintype Λ] {μ Q : Λ → ℝ} {L : ℝ → ℝ → ℝ}
    {m e B k S cost : ℝ} (hc : c.Valid) (hμ : IsLaw μ) (range : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    (first : mean μ Q = m) (entropy : mean μ (fun i => h (Q i)) = e)
    (hm : c.s ≤ m) (lo : c.lo ≤ e) (hi : e ≤ c.hi)
    (all : ∀ i j, 0 ≤ c.gap (L (Q i) (Q j)) (Q i) (Q j))
    (hκ : c.κ = 3 * B - 1 + c.g * k)
    (score : mean μ (fun i => mean μ fun j => L (Q i) (Q j)) + (3 * B - 1) * e ≤ S)
    (price : cost ≤ mean μ (fun i => c.P (Q i) - c.d * G c.o (Q i))) :
    c.z ≤ S + c.g * (k * e - cost) := by
  have h₁ := average hc hμ range first entropy hm lo hi all
  have h₂ := mul_le_mul_of_nonneg_left price hc.g
  rw [hκ] at h₁
  linarith only [h₁, h₂, score]

end Comparison
end Frequency344
