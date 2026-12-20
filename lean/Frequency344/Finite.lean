import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Setoid.Basic

/-! Conditional expectation and entropy on a finite probability space. What is
known about a point is recorded by an equivalence relation. The finer relation
carries more information, and ⊓ joins two pieces of information. -/

noncomputable section
namespace Frequency344
open Finset
open scoped Classical

/-- The indicator of a proposition. -/
def ind (q : Prop) : ℝ := if q then 1 else 0

theorem ind_mem (q : Prop) : ind q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ind
  split <;> norm_num

theorem ind_pos {q : Prop} (h : q) : ind q = 1 := if_pos h

theorem ind_neg {q : Prop} (h : ¬q) : ind q = 0 := if_neg h

theorem ind_not (q : Prop) : ind (¬q) = 1 - ind q := by
  by_cases h : q <;> simp [ind, h]

/-- A finite probability space in which every point has positive mass. -/
structure Space (Ω : Type*) [Fintype Ω] where
  P : Ω → ℝ
  pos : ∀ ω, 0 < P ω
  total : ∑ ω, P ω = 1

/-- The function g is determined by the information s. -/
def Known {Ω β : Type*} (s : Setoid Ω) (g : Ω → β) : Prop := ∀ ω ω', s ω ω' → g ω = g ω'

theorem Known.mono {Ω β : Type*} {s s' : Setoid Ω} {g : Ω → β} (h : Known s' g) (hs : s ≤ s') :
    Known s g := fun _ _ r => h _ _ (hs r)

section Information
variable {Ω : Type*}

theorem same_class {s : Setoid Ω} {ω ω' : Ω} (h : s ω ω') (x : Ω) : s ω x ↔ s ω' x :=
  ⟨fun k => s.trans (s.symm h) k, fun k => s.trans h k⟩

/-- The information contained in one bit. -/
def bit (q : Ω → Prop) : Setoid Ω := Setoid.ker q

theorem bit_iff {q : Ω → Prop} {ω ω' : Ω} : bit q ω ω' ↔ (q ω ↔ q ω') := by
  rw [bit, Setoid.ker_def, eq_iff_iff]

/-- The information contained in the coordinates of S. -/
def obs {α : Type*} (X : Ω → Set α) (S : Set α) : Setoid Ω := Setoid.ker fun ω => X ω ∩ S

variable {α : Type*} {X : Ω → Set α} {S T : Set α}

theorem obs_iff {ω ω' : Ω} : obs X S ω ω' ↔ ∀ i ∈ S, i ∈ X ω ↔ i ∈ X ω' := by
  rw [obs, Setoid.ker_def, Set.ext_iff]
  simp only [Set.mem_inter_iff, and_congr_left_iff]

theorem obs_mono (h : S ⊆ T) : obs X T ≤ obs X S :=
  fun _ _ k => obs_iff.mpr fun i hi => obs_iff.mp k i (h hi)

theorem obs_empty : obs X ∅ = ⊤ := by
  ext ω ω'
  simp [obs_iff]

theorem obs_union : obs X (S ∪ T) = obs X S ⊓ obs X T := by
  ext ω ω'
  simp only [Setoid.inf_iff_and, obs_iff, Set.mem_union, or_imp, forall_and]

theorem obs_insert (i : α) : obs X (insert i S) = bit (fun ω => i ∉ X ω) ⊓ obs X S := by
  ext ω ω'
  rw [Setoid.inf_iff_and, bit_iff, obs_iff, obs_iff, not_iff_not, Set.forall_mem_insert]

end Information

namespace Space
variable {Ω : Type*} [Fintype Ω] (m : Space Ω)

/-- Expectation. -/
def ex (f : Ω → ℝ) : ℝ := ∑ ω, m.P ω * f ω

/-- The probability of the class of ω. -/
def mass (s : Setoid Ω) (ω : Ω) : ℝ := m.ex fun ω' => ind (s ω ω')

/-- Conditional expectation given s. -/
def cond (s : Setoid Ω) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (m.ex fun ω' => ind (s ω ω') * f ω') / m.mass s ω

/-- Shannon entropy of the class of a random point. -/
def H (s : Setoid Ω) : ℝ := -m.ex fun ω => Real.log (m.mass s ω)

variable {m} {s s' : Setoid Ω} {f g : Ω → ℝ}

theorem ex_congr (h : ∀ ω, f ω = g ω) : m.ex f = m.ex g := by rw [funext h]

theorem ex_mono (h : ∀ ω, f ω ≤ g ω) : m.ex f ≤ m.ex g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (m.pos ω).le

theorem ex_nonneg (h : ∀ ω, 0 ≤ f ω) : 0 ≤ m.ex f :=
  sum_nonneg fun ω _ => mul_nonneg (m.pos ω).le (h ω)

theorem ex_add (f g : Ω → ℝ) : m.ex (fun ω => f ω + g ω) = m.ex f + m.ex g := by
  simp only [ex, mul_add, sum_add_distrib]

theorem ex_sub (f g : Ω → ℝ) : m.ex (fun ω => f ω - g ω) = m.ex f - m.ex g := by
  simp only [ex, mul_sub, sum_sub_distrib]

theorem ex_neg (f : Ω → ℝ) : m.ex (fun ω => -f ω) = -m.ex f := by
  simp only [ex, mul_neg, sum_neg_distrib]

theorem ex_mul (a : ℝ) (f : Ω → ℝ) : m.ex (fun ω => a * f ω) = a * m.ex f := by
  simp only [ex, mul_sum, mul_left_comm]

theorem ex_const (a : ℝ) : m.ex (fun _ => a) = a := by
  rw [ex, ← sum_mul, m.total, one_mul]

theorem ex_sum {ι : Type*} (t : Finset ι) (f : ι → Ω → ℝ) :
    m.ex (fun ω => ∑ i ∈ t, f i ω) = ∑ i ∈ t, m.ex (f i) := by
  simp only [ex, mul_sum]
  exact sum_comm

theorem mass_pos (s : Setoid Ω) (ω : Ω) : 0 < m.mass s ω :=
  sum_pos' (fun ω' _ => mul_nonneg (m.pos ω').le (ind_mem _).1)
    ⟨ω, mem_univ _, by simpa [ind, s.refl ω] using m.pos ω⟩

theorem mass_known (s : Setoid Ω) : Known s (m.mass s) := fun _ _ h => by
  simp only [mass, same_class h]

theorem cond_known (s : Setoid Ω) (f : Ω → ℝ) : Known s (m.cond s f) := fun _ _ h => by
  simp only [cond, mass_known s _ _ h, same_class h]

/-- Known factors come out. -/
theorem cond_mul (hg : Known s g) (f : Ω → ℝ) (ω : Ω) :
    m.cond s (fun ω => g ω * f ω) ω = g ω * m.cond s f ω := by
  unfold cond
  rw [← mul_div_assoc, ← ex_mul]
  congr 1
  apply ex_congr
  intro ω'
  by_cases h : s ω ω'
  · rw [hg _ _ h]
    ring
  · simp [ind, h]

theorem ex_cond (s : Setoid Ω) (f : Ω → ℝ) : m.ex (m.cond s f) = m.ex f := by
  unfold ex cond
  simp only [ex, Finset.sum_div, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  have e : ∀ ω', m.P ω' * (m.P ω * (ind (s ω' ω) * f ω) / m.mass s ω') =
      m.P ω * f ω / m.mass s ω * (m.P ω' * ind (s ω ω')) := by
    intro ω'
    by_cases h : s ω ω'
    · rw [← mass_known s _ _ h]
      simp only [ind, h, s.symm h, if_true]
      ring
    · have h' : ¬ s ω' ω := fun k => h (s.symm k)
      simp [ind, h, h']
  rw [sum_congr rfl fun ω' _ => e ω', ← mul_sum]
  exact div_mul_cancel₀ _ (mass_pos s ω).ne'

theorem ex_cond_mul (hg : Known s g) (f : Ω → ℝ) :
    m.ex (fun ω => g ω * m.cond s f ω) = m.ex fun ω => g ω * f ω := by
  rw [← ex_cond s fun ω => g ω * f ω]
  exact ex_congr fun ω => (cond_mul hg f ω).symm

theorem cond_of_known (hg : Known s g) (ω : Ω) : m.cond s g ω = g ω := by
  have h := cond_mul (m := m) hg (fun _ => 1) ω
  simp only [mul_one] at h
  rw [h]
  unfold cond
  simp only [mul_one]
  rw [← mass, div_self (mass_pos s ω).ne', mul_one]

/-- The tower property. -/
theorem cond_cond (h : s ≤ s') (f : Ω → ℝ) (ω : Ω) :
    m.cond s' (m.cond s f) ω = m.cond s' f ω := by
  unfold cond
  congr 1
  exact ex_cond_mul (m := m) (s := s) (g := fun ω' => ind (s' ω ω'))
    (fun x y k => congrArg ind (propext
      ⟨fun l => s'.trans l (h k), fun l => s'.trans l (s'.symm (h k))⟩)) f

theorem cond_mono (h : ∀ ω, f ω ≤ g ω) (ω : Ω) : m.cond s f ω ≤ m.cond s g ω :=
  div_le_div_of_nonneg_right
    (ex_mono fun ω' => mul_le_mul_of_nonneg_left (h ω') (ind_mem _).1) (mass_pos s ω).le

theorem cond_const (a : ℝ) (ω : Ω) : m.cond s (fun _ => a) ω = a :=
  cond_of_known (g := fun _ => a) (fun _ _ _ => rfl) ω

theorem cond_mem {a b : ℝ} (h : ∀ ω, f ω ∈ Set.Icc a b) (ω : Ω) : m.cond s f ω ∈ Set.Icc a b :=
  ⟨(cond_const a ω).symm.trans_le (cond_mono (fun ω => (h ω).1) ω),
    (cond_mono (fun ω => (h ω).2) ω).trans_eq (cond_const b ω)⟩

theorem cond_sub (f g : Ω → ℝ) (ω : Ω) :
    m.cond s (fun ω => f ω - g ω) ω = m.cond s f ω - m.cond s g ω := by
  unfold cond
  rw [← sub_div, ← ex_sub]
  simp only [mul_sub]

theorem cond_not (q : Ω → Prop) (ω : Ω) :
    m.cond s (fun ω => ind (¬ q ω)) ω = 1 - m.cond s (fun ω => ind (q ω)) ω := by
  simp only [ind_not]
  rw [cond_sub, cond_const]

/-- A conditional expectation is a convex combination. -/
theorem cond_eq_sum (f : Ω → ℝ) (ω : Ω) :
    m.cond s f ω = ∑ ω', (m.P ω' * ind (s ω ω') / m.mass s ω) * f ω' := by
  simp only [cond, ex, Finset.sum_div]
  exact sum_congr rfl fun ω' _ => by ring

private theorem weights (s : Setoid Ω) (ω : Ω) :
    (∀ ω' ∈ univ, 0 ≤ m.P ω' * ind (s ω ω') / m.mass s ω) ∧
      ∑ ω', m.P ω' * ind (s ω ω') / m.mass s ω = 1 :=
  ⟨fun ω' _ => div_nonneg (mul_nonneg (m.pos ω').le (ind_mem _).1) (mass_pos s ω).le, by
    rw [← Finset.sum_div]
    exact div_self (mass_pos s ω).ne'⟩

theorem jensen {φ : ℝ → ℝ} {C : Set ℝ} (hφ : ConcaveOn ℝ C φ) (h : ∀ ω, f ω ∈ C) (ω : Ω) :
    m.cond s (fun ω => φ (f ω)) ω ≤ φ (m.cond s f ω) := by
  rw [cond_eq_sum, cond_eq_sum]
  exact hφ.le_map_sum (weights s ω).1 (weights s ω).2 fun ω' _ => h ω'

theorem jensen_pair {φ : ℝ → ℝ → ℝ} {C : Set (ℝ × ℝ)}
    (hφ : ConcaveOn ℝ C fun z => φ z.1 z.2) (h : ∀ ω, (f ω, g ω) ∈ C) (ω : Ω) :
    m.cond s (fun ω => φ (f ω) (g ω)) ω ≤ φ (m.cond s f ω) (m.cond s g ω) := by
  have t := hφ.le_map_sum (weights (m := m) s ω).1 (weights s ω).2 fun ω' _ => h ω'
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul] at t
  simpa only [cond_eq_sum] using t

/-- Expectations are conditional expectations given no information. -/
theorem cond_top (f : Ω → ℝ) (ω : Ω) : m.cond ⊤ f ω = m.ex f := by
  have e (ω' : Ω) : ind ((⊤ : Setoid Ω) ω ω') = 1 := if_pos trivial
  simp only [cond, mass, e, one_mul]
  rw [ex_const, div_one]

theorem nonempty (m : Space Ω) : Nonempty Ω := by
  by_contra h
  have := not_nonempty_iff.mp h
  simpa using m.total

theorem jensen_ex {φ : ℝ → ℝ} {C : Set ℝ} (hφ : ConcaveOn ℝ C φ) (h : ∀ ω, f ω ∈ C) :
    m.ex (fun ω => φ (f ω)) ≤ φ (m.ex f) := by
  obtain ⟨ω⟩ := m.nonempty
  simpa only [cond_top] using jensen (m := m) (s := ⊤) hφ h ω

theorem jensen_ex_pair {φ : ℝ → ℝ → ℝ} {C : Set (ℝ × ℝ)}
    (hφ : ConcaveOn ℝ C fun z => φ z.1 z.2) (h : ∀ ω, (f ω, g ω) ∈ C) :
    m.ex (fun ω => φ (f ω) (g ω)) ≤ φ (m.ex f) (m.ex g) := by
  obtain ⟨ω⟩ := m.nonempty
  simpa only [cond_top] using jensen_pair (m := m) (s := ⊤) hφ h ω

/-- Averaging a concave function of a coarser conditional expectation. -/
theorem coarser {φ : ℝ → ℝ} {C : Set ℝ} (hφ : ConcaveOn ℝ C φ) (hs : s ≤ s')
    (h : ∀ ω, m.cond s f ω ∈ C) :
    m.ex (fun ω => φ (m.cond s f ω)) ≤ m.ex fun ω => φ (m.cond s' f ω) := by
  rw [← ex_cond s' fun ω => φ (m.cond s f ω)]
  apply ex_mono
  intro ω
  rw [← cond_cond hs f]
  exact jensen hφ h ω

/-- The entropy of one bit given s. -/
theorem H_bit (s : Setoid Ω) (q : Ω → Prop) :
    m.H (bit q ⊓ s) - m.H s = m.ex fun ω => Real.binEntropy (m.cond s (fun ω => ind (q ω)) ω) := by
  let r := m.cond s fun ω => ind (q ω)
  have split (ω : Ω) : m.mass (bit q ⊓ s) ω = m.mass s ω * if q ω then r ω else 1 - r ω := by
    have num (q' : Ω → Prop) : m.mass s ω * m.cond s (fun ω => ind (q' ω)) ω =
        m.ex fun ω' => ind (s ω ω') * ind (q' ω') := mul_div_cancel₀ _ (mass_pos s ω).ne'
    have e : (if q ω then r ω else 1 - r ω) = m.cond s (fun ω' => ind (q ω ↔ q ω')) ω := by
      split
      next h => simp only [h, true_iff]; rfl
      next h => simp only [h, false_iff]; exact (cond_not q ω).symm
    rw [e, num]
    apply ex_congr
    intro ω'
    have k : (bit q ⊓ s : Setoid Ω) ω ω' ↔ (q ω ↔ q ω') ∧ s ω ω' := by
      rw [← bit_iff]
      exact Iff.rfl
    by_cases h : s ω ω' <;> by_cases h' : (q ω ↔ q ω') <;> simp [ind, k, h, h']
  have known : Known s r := cond_known s _
  have pos (ω : Ω) : 0 < if q ω then r ω else 1 - r ω :=
    pos_of_mul_pos_right (split ω ▸ mass_pos _ ω) (mass_pos s ω).le
  have point (ω : Ω) : Real.log (m.mass s ω) - Real.log (m.mass (bit q ⊓ s) ω) =
      -((Real.log (r ω) - Real.log (1 - r ω)) * ind (q ω)) - Real.log (1 - r ω) := by
    rw [split, Real.log_mul (mass_pos s ω).ne' (pos ω).ne']
    by_cases h : q ω <;> simp only [ind, h, if_true, if_false] <;> ring
  unfold H
  rw [neg_sub_neg, ← ex_sub, ex_congr point, ex_sub, ex_neg,
    ← ex_cond_mul (g := fun ω => Real.log (r ω) - Real.log (1 - r ω))
      (fun _ _ h => by simp only [known _ _ h]) (fun ω => ind (q ω)), ← ex_neg, ← ex_sub]
  apply ex_congr
  intro ω
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

/-- Probability of a point given its class. -/
theorem H_bot : m.H ⊥ = -m.ex fun ω => Real.log (m.P ω) := by
  unfold H
  congr 1
  apply ex_congr
  intro ω
  congr 1
  rw [mass, ex, sum_eq_single ω]
  · rw [ind_pos (Setoid.refl' _ _), mul_one]
  · intro ω' _ h
    have k : ¬ (⊥ : Setoid Ω) ω ω' := fun k => h (Eq.symm k)
    rw [ind_neg k, mul_zero]
  · simp

/-- If an observation takes at most N values on every class, then its conditional
entropy is at most the average of log N. -/
theorem entropy_cap {β : Type*} (f : Ω → β) (s : Setoid Ω) {N : Ω → ℝ} (pos : ∀ ω, 0 < N ω)
    (known : Known s N) (few : ∀ ω, (((univ.filter fun ω' => s ω ω').image f).card : ℝ) ≤ N ω) :
    m.H (Setoid.ker f ⊓ s) - m.H s ≤ m.ex fun ω => Real.log (N ω) := by
  let s' := Setoid.ker f ⊓ s
  have values (ω : Ω) : (m.ex fun ω' => ind (s ω ω') * (m.mass s' ω')⁻¹) =
      ((univ.filter fun ω' => s ω ω').image f).card := by
    have e : (m.ex fun ω' => ind (s ω ω') * (m.mass s' ω')⁻¹) =
        ∑ ω' ∈ univ.filter fun ω' => s ω ω', m.P ω' * (m.mass s' ω')⁻¹ := by
      rw [ex, sum_filter]
      exact sum_congr rfl fun ω' _ => by by_cases h : s ω ω' <;> simp [ind, h]
    rw [e, ← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx), card_eq_sum_ones,
      Nat.cast_sum]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    have ha' := (mem_filter.mp ha).2
    have cls (x : Ω) : x ∈ (univ.filter fun ω' => s ω ω').filter (fun x => f x = f a) ↔ s' a x := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2.symm, s.trans (s.symm ha') h.1⟩,
        fun h => ⟨s.trans ha' h.2, (Setoid.ker_def.mp h.1).symm⟩⟩
    have flat : ∀ x ∈ (univ.filter fun ω' => s ω ω').filter (fun x => f x = f a),
        m.P x * (m.mass s' x)⁻¹ = m.P x * (m.mass s' a)⁻¹ := fun x hx => by
      rw [mass_known s' _ _ ((cls x).mp hx)]
    rw [sum_congr rfl flat, ← sum_mul]
    have total : ∑ x ∈ (univ.filter fun ω' => s ω ω').filter (fun x => f x = f a), m.P x =
        m.mass s' a := by
      rw [mass, ex, ← sum_filter_add_sum_filter_not univ (fun x => s' a x)
        (fun x => m.P x * ind (s' a x)),
        sum_eq_zero (s := univ.filter fun x => ¬ s' a x) (fun x hx => by
          rw [ind_neg (mem_filter.mp hx).2, mul_zero]), add_zero]
      refine sum_congr (Finset.ext fun x => ?_) fun x hx => ?_
      · rw [cls]
        simp
      · rw [ind_pos (mem_filter.mp hx).2, mul_one]
    rw [total, mul_inv_cancel₀ (mass_pos s' a).ne', Nat.cast_one]
  have point (ω : Ω) : Real.log (m.mass s ω) - Real.log (m.mass s' ω) - Real.log (N ω) ≤
      m.mass s ω / N ω * (m.mass s' ω)⁻¹ - 1 := by
    have a := mass_pos (m := m) s ω
    have b := mass_pos (m := m) s' ω
    have t := Real.log_le_sub_one_of_pos (mul_pos (div_pos a (pos ω)) (inv_pos.mpr b))
    rw [Real.log_mul (div_pos a (pos ω)).ne' (inv_pos.mpr b).ne', Real.log_div a.ne' (pos ω).ne',
      Real.log_inv] at t
    linear_combination t
  have t := ex_mono (m := m) point
  rw [ex_sub, ex_sub, ex_sub, ex_const, ← ex_cond_mul (g := fun ω => m.mass s ω / N ω)
    (fun _ _ h => by simp only [mass_known s _ _ h, known _ _ h])] at t
  have b : (m.ex fun ω => m.mass s ω / N ω * m.cond s (fun ω => (m.mass s' ω)⁻¹) ω) ≤ 1 := by
    refine (ex_mono (m := m) (g := fun _ => 1) fun ω => ?_).trans_eq (ex_const 1)
    rw [cond, values, div_mul_div_comm, mul_comm (m.mass s ω), mul_div_mul_right _ _ (mass_pos s ω).ne']
    exact div_le_one_of_le₀ (few ω) (pos ω).le
  unfold H
  change -(m.ex fun ω => Real.log (m.mass s' ω)) - _ ≤ _
  linear_combination t + b

end Space

section Product
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (m : Space Ω) (m' : Space Ω')

/-- Two independent points. -/
def Space.prod : Space (Ω × Ω') where
  P ω := m.P ω.1 * m'.P ω.2
  pos ω := mul_pos (m.pos _) (m'.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, m'.total, mul_one, m.total]

variable {m m'}

theorem Space.ex_prod (f : Ω × Ω' → ℝ) :
    (m.prod m').ex f = m'.ex fun b => m.ex fun a => f (a, b) := by
  simp only [Space.ex, Space.prod, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem Space.ex_split (f : Ω → ℝ) (g : Ω' → ℝ) :
    (m.prod m').ex (fun ω => f ω.1 * g ω.2) = m.ex f * m'.ex g := by
  rw [Space.ex_prod]
  simp only [mul_comm (f _) _, Space.ex_mul]
  simp only [mul_comm (g _) _, Space.ex_mul]

/-- If the class of (a, b) is a rectangle, then conditional expectations of
products split. -/
theorem Space.cond_rectangle {s : Setoid (Ω × Ω')} {r : Setoid Ω} {r' : Setoid Ω'} {a : Ω} {b : Ω'}
    (h : ∀ a' b', s (a, b) (a', b') ↔ r a a' ∧ r' b b') (f : Ω → ℝ) (g : Ω' → ℝ) :
    (m.prod m').cond s (fun ω => f ω.1 * g ω.2) (a, b) = m.cond r f a * m'.cond r' g b := by
  have e (f : Ω → ℝ) (g : Ω' → ℝ) :
      ((m.prod m').ex fun ω' => ind (s (a, b) ω') * (f ω'.1 * g ω'.2)) =
        (m.ex fun a' => ind (r a a') * f a') * m'.ex fun b' => ind (r' b b') * g b' := by
    rw [← Space.ex_split]
    refine Space.ex_congr fun ω' => ?_
    have k := h ω'.1 ω'.2
    by_cases h₁ : r a ω'.1 <;> by_cases h₂ : r' b ω'.2 <;> simp [ind, k, h₁, h₂]
  have e₁ := e (fun _ => 1) (fun _ => 1)
  simp only [mul_one] at e₁
  unfold Space.cond Space.mass
  rw [e, e₁, mul_div_mul_comm]

/-- Entropies of independent points add. -/
theorem Space.H_prod (s : Setoid Ω) (s' : Setoid Ω') :
    (m.prod m').H (s.prod s') = m.H s + m'.H s' := by
  have e (ω : Ω × Ω') : (m.prod m').mass (s.prod s') ω = m.mass s ω.1 * m'.mass s' ω.2 := by
    unfold Space.mass
    rw [← Space.ex_split]
    refine Space.ex_congr fun ω' => ?_
    have k : (s.prod s') ω ω' ↔ s ω.1 ω'.1 ∧ s' ω.2 ω'.2 := Iff.rfl
    by_cases h₁ : s ω.1 ω'.1 <;> by_cases h₂ : s' ω.2 ω'.2 <;> simp [ind, k, h₁, h₂]
  unfold Space.H
  rw [← neg_add, Space.ex_congr (f := fun ω => Real.log ((m.prod m').mass (s.prod s') ω))
    (g := fun ω => Real.log (m.mass s ω.1) + Real.log (m'.mass s' ω.2)) fun ω => by
      rw [e, Real.log_mul (Space.mass_pos _ _).ne' (Space.mass_pos _ _).ne'], Space.ex_add,
    Space.ex_prod, Space.ex_prod]
  simp only [Space.ex_const]

end Product
end Frequency344
