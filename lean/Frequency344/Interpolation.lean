import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The interpolation between the two ends of a moment band in Proposition 5.2. -/

namespace Frequency344

theorem endpoint_interpolation (u n₀ n₁ b₀ b₁ a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hn : n₁ ≤ n₀) (hb : b₀ ≤ b₁) :
    ((1-a)*n₀ + a*n₁) * (u - ((1-a)*b₀ + a*b₁)) ≤
      (1-a)*n₀*(u-b₀) + a*n₁*(u-b₁) := by
  have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
    (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hb))
  linarith only [h]

end Frequency344
