import Frequency344.Clock

/-! The entropy bookkeeping is symbolic over the reals. The inputs below
are stated as hypotheses so the external proof obligations are visible. -/

noncomputable section
namespace Frequency344

/-- Finitely many coordinates and public outcomes. For every coordinate the node
has the clock law. The entries are indexed by the coordinate and not by its
position, since the law of the node given the position is different. -/
structure Experiment where
  Coord : Type
  Outcome : Type
  [coords : Fintype Coord]
  [outcomes : Fintype Outcome]
  prob : Outcome → ℝ
  entry : Coord → Outcome → Entry
  nonneg : ∀ a, 0 ≤ prob a
  totalMass : ∑ a, prob a = 1
  law : ∀ i, ClockLaw prob (fun a => (entry i a).table.node)

attribute [instance] Experiment.coords Experiment.outcomes

def Experiment.total (d : Experiment) (f : Entry → ℝ) : ℝ :=
  ∑ i, avg d.prob (fun a => f (d.entry i a))

/-- The orderwise chain rule and the three inequalities of the entropy balance.
The local inputs are the bounds before mixing on one applicable strip. -/
structure Estimates (d : Experiment) (H₀ HZ cap T A tail : ℝ) : Prop where
  supported : ∀ i a, (d.entry i a).supported
  chain : ∀ a, ∑ i, (d.entry i a).entropy = H₀ - T
  support : HZ ≤ cap
  resampling : d.total Entry.score + tail ≤ B * (HZ - H₀) + (cap - H₀) / 2
  cost : d.total Entry.correction ≤ HZ - H₀ + A
  tailBound : ρ * T + γ * A ≤ tail

variable {d : Experiment} {H₀ HZ cap T A tail : ℝ}

theorem averaged_chain (h : Estimates d H₀ HZ cap T A tail) :
    d.total Entry.entropy = H₀ - T := by
  unfold Experiment.total avg
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h.chain]
  rw [← Finset.sum_mul, d.totalMass, one_mul]

theorem averaged_core (h : Estimates d H₀ HZ cap T A tail) :
    ρ * (H₀ - T) ≤ d.total Entry.score + γ * d.total Entry.correction := by
  rw [← averaged_chain h]
  unfold Experiment.total
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    coordinate (x := d.entry i) d.nonneg (d.law i) (h.supported i)

/-- Equation (2.3) of Shao and Zhou, now using the averaged core. -/
theorem core_cost (h : Estimates d H₀ HZ cap T A tail) :
    ρ * (H₀ - T) - γ * (HZ - H₀ + A) ≤ d.total Entry.score := by
  have hg : 0 ≤ γ := by norm_num [γ]
  linarith only [averaged_core h, mul_le_mul_of_nonneg_left h.cost hg]

theorem balance (h : Estimates d H₀ HZ cap T A tail) :
    ρ * H₀ ≤ K * (cap - H₀) := by
  have hg : 0 ≤ B + γ := by norm_num [B, γ]
  unfold K
  linarith only [core_cost h, h.resampling, h.tailBound,
    mul_le_mul_of_nonneg_left h.support hg]

/-- The two signal entropies are t log n and (2t - t²) log n. -/
theorem entropy_rate {t L : ℝ}
    (ht : 0 < t) (hL : 0 < L)
    (h : Estimates d (t * L) HZ ((2 * t - t^2) * L) T A tail) :
    ρ ≤ K * (1 - t) := by
  apply le_of_mul_le_mul_right _ (mul_pos ht hL)
  calc
    _ ≤ _ := balance h
    _ = _ := by ring

def bound : ℝ := 701604297 / 1735355000

theorem exact_bound : p * K / (K - ρ) = bound ∧ (4043 : ℝ) / 10000 < bound := by
  norm_num [p, K, B, γ, ρ, bound]

/-- Choosing t = 1 first excludes P ≤ p. Then the choice t = p / P
gives the claimed exact rational lower bound. -/
theorem frequency_of_rates {P : ℝ}
    (rates : ∀ t : ℝ, 0 < t → t ≤ 1 → t * P ≤ p → ρ ≤ K * (1 - t)) :
    bound ≤ P := by
  have hp : 0 < p := by norm_num [p]
  have hr : 0 < ρ := by norm_num [ρ]
  have hP : p < P := by
    by_contra! h
    have hu := rates 1 zero_lt_one le_rfl (by simpa using h)
    rw [sub_self, mul_zero] at hu
    exact hr.not_ge hu
  have hpos := hp.trans hP
  have hc := rates (p / P) (div_pos hp hpos) ((div_le_one hpos).mpr hP.le)
    (by rw [div_mul_cancel₀ _ hpos.ne'])
  have ht := mul_le_mul_of_nonneg_right hc hpos.le
  rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at ht
  rw [← exact_bound.1]
  apply (div_le_iff₀ (by norm_num [K, B, γ, ρ] : 0 < K - ρ)).mpr
  linarith only [ht]

end Frequency344
