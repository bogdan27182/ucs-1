import Frequency344.Bounds

/-! Check the auxiliary affine bounds, including positive-length
intersections and the mixture arithmetic at every marked strip. -/

noncomputable section
namespace Frequency344

def Plain.clip (a : Plain) (r : Strip) : Strip :=
  ⟨max a.lo r.lo, min a.hi r.hi, 0, .common⟩

def active (r : Strip) : List Plain :=
  auxiliary.filter fun a => (a.clip r).lo < (a.clip r).hi

def Plain.atEntropy (a : Plain) (e : ℝ) : ℝ :=
  (a.base - (a.tilt : ℝ) * e) / 100000000000

theorem auxiliary_intervals :
    auxiliary.length = 15 ∧ contiguous 49000000 70000000
      (auxiliary.map fun a => ⟨a.lo, a.hi, 0, .common⟩) = true := by
  decide

/-- At the right endpoint of each nonempty piece. All tilts are
nonnegative, so this is the smaller value of the affine function. -/
def priceCheck (r : Strip) (v : ℤ) (a : Plain) : Bool :=
  decide (v + (a.tilt : ℤ) * (a.clip r).hi ≤ (a.base : ℤ) * 100000000)

def mixtureCheck (r : Strip) : Bool :=
  match r.basis with
  | .common => true
  | .mixed m v =>
    decide (r.lo < r.hi) &&
    contiguous r.lo r.hi ((active r).map (fun a => a.clip r)) &&
    (active r).all (priceCheck r v) &&
    decide ((r.score : ℤ) * 100000 * 13507492448 ≤ 12362800000 * m + 1144692448 * v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem all_mixtures (t : Table) : (strips t).all mixtureCheck = true := by
  cases t <;> decide

def preScore (v : ℤ) : ℝ := v / 10000000000000000000

theorem affine_lower {r : Strip} {v : ℤ} {a : Plain} {e : ℝ}
    (hp : priceCheck r v a = true) (he : (a.clip r).contains e) :
    preScore v ≤ a.atEntropy e := by
  simp only [priceCheck, decide_eq_true_eq] at hp
  have h : (v : ℝ) + (a.tilt : ℝ) * (a.clip r).hi ≤ (a.base : ℝ) * 100000000 := by
    exact_mod_cast hp
  unfold preScore Plain.atEntropy
  linarith only [h, mul_le_mul_of_nonneg_left he.2 (Nat.cast_nonneg (α := ℝ) a.tilt)]

theorem plain_piece {r : Strip} {e : ℝ}
    (he : r.contains e) (hlt : r.lo < r.hi)
    (hc : contiguous r.lo r.hi ((active r).map (fun a => a.clip r)) = true) :
    ∃ a ∈ active r, (a.clip r).contains e := by
  obtain ⟨s, hs, hse⟩ := covers hc hlt he.1 he.2
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  exact ⟨a, ha, hse⟩

/-- Local score assumptions upstream of the numerical mixture and clock offset. -/
def LocalBounds (r : Strip) (e sm su D : ℝ) : Prop :=
  match r.basis with
  | .common => r.lower ≤ sm + γ * D ∧ r.lower ≤ su + γ * D
  | .mixed m _ =>
    preScore m ≤ sm + γm * D ∧
    ∀ a ∈ active r, (a.clip r).contains e → a.atEntropy e ≤ su

theorem mixed_strip {t : Table} {r : Strip} {e sm su D : ℝ}
    (hr : r ∈ strips t) (he : r.contains e) (ext : LocalBounds r e sm su D) :
    r.lower ≤ (1 - w) * sm + w * su + γ * D := by
  have hc := List.all_eq_true.mp (all_mixtures t) r hr
  cases hb : r.basis with
  | common =>
    simp only [LocalBounds, hb] at ext
    have hu := mul_le_mul_of_nonneg_left ext.2 (show 0 ≤ w by linarith [reserve.1])
    have hm := mul_le_mul_of_nonneg_left ext.1 (sub_nonneg.mpr reserve.2.1.le)
    linarith only [hm, hu]
  | mixed m v =>
    simp only [LocalBounds, hb] at ext
    simp only [mixtureCheck, hb, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨a, ha, he'⟩ := plain_piece he hc.1.1.1 hc.1.1.2
    have price := affine_lower (List.all_eq_true.mp hc.1.2 a ha) he'
    have hv := price.trans (ext.2 a ha he')
    apply le_trans _ (mix_bound ext.1 hv)
    have h : (r.score : ℝ) * 100000 * 13507492448 ≤
        12362800000 * (m : ℝ) + 1144692448 * (v : ℝ) := by
      exact_mod_cast hc.2
    unfold Strip.lower preScore w γ γm
    linarith only [h]

end Frequency344
