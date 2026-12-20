import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The scalar part of the 344 ppm argument. The entropy inequalities are
explicit hypotheses, including their common correction and entropy cap.
The interval certificates and the reduction to these hypotheses are external.
-/

namespace Frequency344
noncomputable section

def p : ℝ := 4042 / 10000
def B : ℝ := 765 / 1000
def gamma : ℝ := 123628 / 1000000
def marked : ℝ := 13507492448 / 100000000000
def rho : ℝ := 344 / 1000000
def w : ℝ := 1 - gamma / marked

theorem reserve :
    (84745 : ℝ) / 1000000 ≤ w ∧ w < 1 ∧ (1 - w) * marked = gamma := by
  norm_num [w, gamma, marked]

theorem clock_average (late early0 earlyHalf early1 : ℝ)
    (hl : 0 ≤ late) (h0 : 15 / 1000000 ≤ early0)
    (hh : 0 ≤ earlyHalf) (h1 : -(15 / 1000000) ≤ early1) :
    0 ≤ (16 * late + early0 + 2 * earlyHalf + early1) / 20 := by
  linarith

theorem endpoint_interpolation (u n₀ n₁ b₀ b₁ a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hn : n₁ ≤ n₀) (hb : b₀ ≤ b₁) :
    ((1-a)*n₀ + a*n₁) * (u - ((1-a)*b₀ + a*b₁)) ≤
      (1-a)*n₀*(u-b₀) + a*n₁*(u-b₁) := by
  have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
    (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hb))
  linarith only [h]

/-- The entropy estimates for one choice of the thinning probability. -/
def Estimates (t : ℝ) : Prop :=
  ∃ H₀ HZ SV SI T A : ℝ,
    0 < H₀ ∧ HZ ≤ (2-t)*H₀ ∧
    SV + SI ≤ B*(HZ-H₀) + ((2-t)*H₀-H₀)/2 ∧
    rho*(H₀-T) - gamma*(HZ-H₀+A) ≤ SV ∧
    rho*T + gamma*A ≤ SI

theorem thinning_limit {t : ℝ} (h : Estimates t) :
    t ≤ 1388284 / 1388628 := by
  obtain ⟨H₀, HZ, SV, SI, T, A, hp, hcap, hsum, hcore, htail⟩ := h
  unfold B gamma rho at *
  apply le_of_mul_le_mul_right _ hp
  linarith only [hcap, hsum, hcore, htail]

theorem frequency_of_estimates (pStar : ℝ)
    (est : ∀ t : ℝ, 0 < t → t ≤ 1 → t*pStar ≤ p → Estimates t) :
    (701604297 : ℝ) / 1735355000 ≤ pStar := by
  have hp : p < pStar := by
    by_contra! h
    have hu := thinning_limit (est 1 (by norm_num) le_rfl (by simpa using h))
    norm_num at hu
  have ppos : 0 < p := by norm_num [p]
  have hpos := lt_trans ppos hp
  have hu := thinning_limit (est (p/pStar) (div_pos ppos hpos)
    ((div_le_one hpos).mpr hp.le) (le_of_eq (div_mul_cancel₀ _ hpos.ne')))
  have hb := (div_le_iff₀ hpos).mp hu
  unfold p at hb
  linarith only [hb]

theorem threshold : (4043 : ℝ) / 10000 < 701604297 / 1735355000 := by
  norm_num

end
end Frequency344
