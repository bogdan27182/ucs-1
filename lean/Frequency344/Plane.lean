import Frequency344.Corner

/-! Lemma 5.4 and the reduction of the plane inequality (5.5) to finitely many
values of v. The minimum over the error β is computed on each half interval. -/

noncomputable section
namespace Frequency344
open Set
open Real (binEntropy log exp log_inv log_exp log_le_log log_lt_log_iff log_pos exp_pos
  exp_lt_one_iff strictConcave_binEntropy)

local notation "h" => binEntropy

/-- The pairing function of Section 2. -/
def J (x β : ℝ) : ℝ := (x + β) * h (x / (x + β))

/-- The least possible absence probability error at v. -/
def u (v : ℝ) : ℝ := min v (1 - v)

/-- One inequality in (2.1). -/
theorem J_le {x β r : ℝ} (hx : 0 ≤ x) (hβ : 0 ≤ β) (hr : 0 < r) (hr' : r < 1) :
    J x β ≤ -(x * log (1 - r)) - β * log r := by
  rcases (add_nonneg hx hβ).eq_or_lt with he | hp
  · obtain rfl : x = 0 := by linarith only [hx, hβ, he]
    obtain rfl : β = 0 := by linarith only [he]
    simp [J]
  have t := entropy_le_tangent (sub_pos.mpr hr') (by linarith only [hr] : 1 - r < 1)
    (div_nonneg hx hp.le) ((div_le_one hp).mpr (by linarith only [hβ]))
  have t' := mul_le_mul_of_nonneg_left t hp.le
  have e₁ : (x + β) * (x / (x + β)) = x := mul_div_cancel₀ _ hp.ne'
  unfold tangent at t'
  rw [sub_sub_cancel] at t'
  unfold J
  linear_combination t' + (log r - log (1 - r)) * e₁

/-- Equality holds in (2.1) at the optimal ratio. -/
theorem J_eq {x β r : ℝ} (hx : 0 ≤ x) (hβ : 0 ≤ β) (ratio : β * (1 - r) = x * r) :
    J x β = -(x * log (1 - r)) - β * log r := by
  rcases (add_nonneg hx hβ).eq_or_lt with he | hp
  · obtain rfl : x = 0 := by linarith only [hx, hβ, he]
    obtain rfl : β = 0 := by linarith only [he]
    simp [J]
  have q : x / (x + β) = 1 - r := by
    rw [div_eq_iff hp.ne']
    linear_combination -ratio
  unfold J
  rw [q, ← tangent_self, tangent, sub_sub_cancel]
  linear_combination (log r - log (1 - r)) * ratio

/-- The function g of Section 5.4. -/
def g (a L v : ℝ) : ℝ := sInf ((fun β => L * β - a * J (1 - v) β) '' Icc 0 (u v))

section Minimum
variable {a L v : ℝ}

theorem u_nonneg (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ u v := le_min hv.1 (sub_nonneg.mpr hv.2)

private theorem below {r β : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r < 1)
    (hβ : 0 ≤ β) : a * ((1 - v) * log (1 - r)) + β * (L + a * log r) ≤ L * β - a * J (1 - v) β := by
  have t := mul_le_mul_of_nonneg_left (J_le (sub_nonneg.mpr hv.2) hβ hr hr') ha
  linarith only [t]

private theorem bounded (ha : 0 ≤ a) (hv : v ∈ Icc (0 : ℝ) 1) :
    BddBelow ((fun β => L * β - a * J (1 - v) β) '' Icc 0 (u v)) := by
  refine ⟨a * ((1 - v) * log (1 - 1 / 2)) + min 0 (u v * (L + a * log (1 / 2))), ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  refine le_trans (add_le_add_right ?_ _)
    (below ha hv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hβ.1)
  rcases le_total 0 (L + a * log (1 / 2)) with hs | hs
  · exact (min_le_left _ _).trans (mul_nonneg hβ.1 hs)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hβ.2 hs)

/-- The bound (5.9), used at the interior grid points. -/
theorem tangent_bound {z : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0 : ℝ) 1) (hz : 0 < z) (hz' : z < 1) :
    a * (1 - v) * log (1 - z) + u v * min 0 (L + a * log z) ≤ g a L v := by
  apply le_csInf ((nonempty_Icc.mpr (u_nonneg hv)).image _)
  rintro _ ⟨β, hβ, rfl⟩
  have t := below (L := L) ha hv hz hz' hβ.1
  have s₁ := mul_le_mul_of_nonpos_right hβ.2 (min_le_left 0 (L + a * log z))
  have s₂ := mul_le_mul_of_nonneg_left (min_le_right 0 (L + a * log z)) hβ.1
  simp only
  linarith only [t, s₁, s₂]

/-- A feasible β at which the tangent is sharp gives the minimum. -/
private theorem g_eq {r β₀ : ℝ} (ha : 0 ≤ a) (hv : v ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r < 1)
    (hβ : β₀ ∈ Icc 0 (u v)) (ratio : β₀ * (1 - r) = (1 - v) * r)
    (best : ∀ β ∈ Icc 0 (u v), β₀ * (L + a * log r) ≤ β * (L + a * log r)) :
    g a L v = a * ((1 - v) * log (1 - r)) + β₀ * (L + a * log r) := by
  refine IsLeast.csInf_eq ⟨⟨β₀, hβ, ?_⟩, ?_⟩
  · simp only
    rw [J_eq (sub_nonneg.mpr hv.2) hβ.1 ratio]
    ring
  · rintro _ ⟨β, hb, rfl⟩
    exact (add_le_add_right (best β hb) _).trans (below ha hv hr hr' hb.1)

private theorem g_zero : g a L 0 = 0 := by
  simp [g, u, J]

private theorem g_free (hL : 0 ≤ L) (hv : v ∈ Icc (0 : ℝ) 1) : g 0 L v = 0 := by
  refine IsLeast.csInf_eq ⟨⟨0, left_mem_Icc.mpr (u_nonneg hv), by simp⟩, ?_⟩
  rintro _ ⟨β, hb, rfl⟩
  simpa using mul_nonneg hL hb.1

/-- On the left half the constraint β ≤ v is active when L + a log v ≤ 0. -/
private theorem g_left (ha : 0 ≤ a) (hv : 0 < v) (hv' : v ≤ 1 / 2) (hL : L + a * log v ≤ 0) :
    g a L v + a * h v = L * v := by
  have hu : u v = v := min_eq_left (by linarith only [hv'])
  rw [g_eq (r := v) (β₀ := v) ha ⟨hv.le, by linarith only [hv']⟩ hv (by linarith only [hv'])
    (by rw [hu]; exact right_mem_Icc.mpr hv.le) (by ring)
    fun β hb => mul_le_mul_of_nonpos_right (by rw [hu] at hb; exact hb.2) hL,
    ← tangent_self, tangent]
  ring

private theorem g_right (ha : 0 ≤ a) (hv : v ∈ Icc (1 / 2 : ℝ) 1) (hL : L ≤ a * log 2) :
    g a L v = (L - 2 * (a * log 2)) * (1 - v) := by
  have hu : u v = 1 - v := min_eq_right (by linarith only [hv.1])
  have hl : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
  rw [g_eq (r := 1 / 2) (β₀ := 1 - v) ha ⟨by linarith only [hv.1], hv.2⟩ (by norm_num)
    (by norm_num) (by rw [hu]; exact right_mem_Icc.mpr (sub_nonneg.mpr hv.2)) (by ring)
    fun β hb => mul_le_mul_of_nonpos_right (by rw [hu] at hb; exact hb.2)
      (by rw [hl]; linarith only [hL])]
  norm_num only [hl]
  ring

/-- For large L the two pieces join into the function with a tangent on the left. -/
private theorem g_large (ha : 0 < a) (hL : a * log 2 < L) (hv : v ∈ Icc (0 : ℝ) 1) :
    g a L v + a * h v =
      a * (lifted (exp (-L / a)) v + (1 - v) * log (1 - exp (-L / a))) := by
  set z := exp (-L / a) with hz
  have pos : 0 < z := exp_pos _
  have hl : a * log z = -L := by rw [hz, log_exp]; field_simp
  have half : z < 1 / 2 := by
    rw [← log_lt_log_iff pos (by norm_num), one_div, log_inv]
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [hl]
    linarith only [hL]
  by_cases hlt : v < z
  · rw [lifted, G, if_pos hlt, tangent]
    rcases hv.1.eq_or_lt with rfl | hp
    · rw [g_zero]
      simp
    rw [g_left ha.le hp (hlt.trans half).le (by
      have := mul_le_mul_of_nonneg_left (log_le_log hp hlt.le) ha.le
      rw [hl] at this
      linarith only [this])]
    linear_combination v * hl
  · have hle := not_lt.mp hlt
    have hw : 0 < 1 - z := by linarith only [half]
    have ratio : (1 - v) * z / (1 - z) * (1 - z) = (1 - v) * z := div_mul_cancel₀ _ hw.ne'
    have hβ : (1 - v) * z / (1 - z) ∈ Icc 0 (u v) := by
      refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) pos.le) hw.le, le_min ?_ ?_⟩
      · rw [div_le_iff₀ hw]
        linarith only [hle]
      · rw [div_le_iff₀ hw]
        exact mul_le_mul_of_nonneg_left (by linarith only [half]) (sub_nonneg.mpr hv.2)
    have hs : L + a * log z = 0 := by rw [hl, add_neg_cancel]
    rw [g_eq ha.le hv pos (by linarith only [half]) hβ ratio (fun β _ => by rw [hs, mul_zero, mul_zero]),
      hs, lifted, G, if_neg hlt]
    ring

end Minimum

private theorem affine_concave {s : Set ℝ} (hs : Convex ℝ s) (m k : ℝ) :
    ConcaveOn ℝ s fun x => m + k * x := by
  refine ⟨hs, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination m * hpq

private theorem congr {s : Set ℝ} {f k : ℝ → ℝ} (hf : ConcaveOn ℝ s f) (he : ∀ x ∈ s, k x = f x) :
    ConcaveOn ℝ s k :=
  hf.congr fun x hx => (he x hx).symm

private theorem large_concave {a L : ℝ} (ha : 0 < a) (hL : a * log 2 < L) :
    ConcaveOn ℝ (Icc 0 1) fun v => g a L v + a * h v := by
  have hz : exp (-L / a) < 1 := by
    rw [exp_lt_one_iff, neg_div]
    exact neg_neg_of_pos (div_pos ((mul_pos ha (log_pos one_lt_two)).trans hL) ha)
  have f := ((lifted_concave (exp_pos _) hz).add (affine_concave (convex_Icc 0 1)
    (log (1 - exp (-L / a))) (-log (1 - exp (-L / a))))).smul ha.le
  refine congr f fun v hv => ?_
  simp only [g_large ha hL hv, smul_eq_mul, Pi.add_apply]
  ring

/-- Lemma 5.4 on the left half interval. -/
theorem concave_left_half {a : ℝ} (ha : 0 ≤ a) (L : ℝ) :
    ConcaveOn ℝ (Icc 0 (1 / 2)) fun v => g a L v + a * h v := by
  have sub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  rcases le_or_gt L (a * log 2) with hL | hL
  · refine congr (affine_concave (convex_Icc _ _) 0 L) fun v hv => ?_
    rcases hv.1.eq_or_lt with rfl | hp
    · simp [g_zero]
    rw [g_left ha hp hv.2, zero_add]
    have hl := mul_le_mul_of_nonneg_left (log_le_log hp hv.2) ha
    rw [one_div, log_inv] at hl
    linarith only [hl, hL]
  rcases ha.eq_or_lt with rfl | hp
  · refine congr (affine_concave (convex_Icc _ _) 0 0) fun v hv => ?_
    rw [g_free (by linarith only [hL]) (sub hv)]
    ring
  · exact (large_concave hp hL).subset sub (convex_Icc _ _)

/-- Lemma 5.4 on the right half interval. -/
theorem concave_right_half {a : ℝ} (ha : 0 ≤ a) (L : ℝ) :
    ConcaveOn ℝ (Icc (1 / 2) 1) fun v => g a L v + a * h v := by
  have sub : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hh := (strictConcave_binEntropy.concaveOn.subset sub (convex_Icc _ _)).smul ha
  rcases le_or_gt L (a * log 2) with hL | hL
  · refine congr ((affine_concave (convex_Icc _ _) (L - 2 * (a * log 2))
      (-(L - 2 * (a * log 2)))).add hh) fun v hv => ?_
    simp only [g_right ha hv hL, smul_eq_mul, Pi.add_apply]
    ring
  rcases ha.eq_or_lt with rfl | hp
  · refine congr (affine_concave (convex_Icc _ _) 0 0) fun v hv => ?_
    rw [g_free (by linarith only [hL]) (sub hv)]
    ring
  · exact (large_concave hp hL).subset sub (convex_Icc _ _)

section Planes
variable {ι : Type*} [Fintype ι]

/-- The left side of (5.8). -/
def planeLeft (π y : ι → ℝ) (a D L v : ℝ) : ℝ :=
  mean π (fun i => h (y i * v)) + g a L v + a * h v - D * v

private theorem product_concave {π y : ι → ℝ} (hπ : IsLaw π) (grid : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ConcaveOn ℝ (Icc 0 1) fun v => mean π fun i => h (y i * v) := by
  refine ⟨convex_Icc 0 1, fun v hv w hw p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  rw [← mean_smul, ← mean_smul, ← mean_add]
  refine mean_mono hπ fun i => ?_
  have mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : y i * x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (grid i).1 hx.1, mul_le_one₀ (grid i).2 hx.1 hx.2⟩
  have t := strictConcave_binEntropy.concaveOn.2 (mem hv) (mem hw) hp hq hpq
  simp only [smul_eq_mul] at t
  rwa [show y i * (p * v + q * w) = p * (y i * v) + q * (y i * w) by ring]

/-- On a cell inside one half interval the left side of (5.8) is concave. An affine
upper bound for the right side therefore has to be compared only at the two ends. -/
theorem plane_cell {π y : ι → ℝ} {a D L v₀ v₁ v m k right : ℝ} (hπ : IsLaw π)
    (grid : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (ha : 0 ≤ a)
    (half : Icc v₀ v₁ ⊆ Icc 0 (1 / 2) ∨ Icc v₀ v₁ ⊆ Icc (1 / 2) 1) (hv : v ∈ Icc v₀ v₁)
    (end₀ : m + k * v₀ ≤ planeLeft π y a D L v₀) (end₁ : m + k * v₁ ≤ planeLeft π y a D L v₁)
    (upper : right ≤ m + k * v) : right ≤ planeLeft π y a D L v := by
  have hle := hv.1.trans hv.2
  have inside : Icc v₀ v₁ ⊆ Icc (0 : ℝ) 1 := by
    rcases half with hs | hs
    · exact hs.trans (Icc_subset_Icc le_rfl (by norm_num))
    · exact hs.trans (Icc_subset_Icc (by norm_num) le_rfl)
  have f₁ := (product_concave hπ grid).subset inside (convex_Icc _ _)
  have f₂ : ConcaveOn ℝ (Icc v₀ v₁) fun v => g a L v + a * h v := by
    rcases half with hs | hs
    · exact (concave_left_half ha L).subset hs (convex_Icc _ _)
    · exact (concave_right_half ha L).subset hs (convex_Icc _ _)
  have f := (f₁.add f₂).add (affine_concave (convex_Icc v₀ v₁) (-m) (-(D + k)))
  have t := f.min_le_of_mem_Icc (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hv
  simp only [Pi.add_apply] at t
  unfold planeLeft at *
  have t₀ : 0 ≤ mean π (fun i => h (y i * v)) + (g a L v + a * h v) + (-m + -(D + k) * v) := by
    refine le_trans (le_min ?_ ?_) t
    · linarith only [end₀]
    · linarith only [end₁]
  linarith only [t₀, upper]

/-- The function Ψ of (5.2) at a grid point. The last term contains the function j. -/
def Psi (θ α ξ ν : ℝ) (j : ℝ → ℝ) (y v β : ℝ) : ℝ :=
  h (y * v) - (θ * y + α * (y - u y)) * h v -
    (1 - y) * ((θ - ξ) * J (1 - v) β + ν * j v)

/-- Inequality (5.8) implies the plane inequality (5.5). -/
theorem plane_of_reduced {π y : ι → ℝ} {θ α ξ ν k D L v β : ℝ} {j : ℝ → ℝ} (hπ : IsLaw π)
    (grid : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hξ : ξ ≤ θ) (hv : v ∈ Icc (0 : ℝ) 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ u v)
    (reduced : k + (θ * mean π y + α * (mean π y - mean π (fun i => u (y i))) +
        (θ - ξ) * (1 - mean π y)) * h v + ν * (1 - mean π y) * j v ≤
      planeLeft π y ((θ - ξ) * (1 - mean π y)) D L v) :
    k + D * v - L * β ≤ mean π (fun i => Psi θ α ξ ν j (y i) v β) := by
  have hq : mean π y ≤ 1 := by
    simpa [mean_const hπ.total] using mean_mono hπ (g := fun _ => 1) fun i => (grid i).2
  have ha : 0 ≤ (θ - ξ) * (1 - mean π y) :=
    mul_nonneg (sub_nonneg.mpr hξ) (sub_nonneg.mpr hq)
  have least : g ((θ - ξ) * (1 - mean π y)) L v ≤
      L * β - (θ - ξ) * (1 - mean π y) * J (1 - v) β :=
    csInf_le (bounded ha hv) ⟨β, ⟨hβ, hβ'⟩, rfl⟩
  have expand : mean π (fun i => Psi θ α ξ ν j (y i) v β) =
      mean π (fun i => h (y i * v)) -
        (θ * mean π y + α * (mean π y - mean π (fun i => u (y i)))) * h v -
        (1 - mean π y) * ((θ - ξ) * J (1 - v) β + ν * j v) := by
    have e : (fun i => Psi θ α ξ ν j (y i) v β) = fun i => h (y i * v) +
        (-(θ + α) * h v + ((θ - ξ) * J (1 - v) β + ν * j v)) * y i +
        (α * h v) * u (y i) + -((θ - ξ) * J (1 - v) β + ν * j v) := by
      funext i
      unfold Psi
      ring
    rw [e, mean_add, mean_add, mean_add, mean_smul, mean_smul, mean_const hπ.total]
    ring
  rw [expand]
  unfold planeLeft at reduced
  linarith only [reduced, least]

end Planes
end Frequency344
