import Frequency344.Entropy
import Frequency344.Plane

/-! A finite family can have infinite members. Reduce to the finite
set of its nonzero incidence patterns, then apply the entropy argument.
The only external hypothesis of the final result is EntropyInputs. -/

noncomputable section
namespace Frequency344
open scoped Classical
universe u

variable {α : Type u}

def frequency (F : Finset (Set α)) (x : α) : ℝ :=
  ((F.filter (fun A => x ∈ A)).card : ℝ) / F.card

/-- External mathematical input for a finite ground set. These are precisely
the data needed from the entropy construction and the numerical lower
bounds. They do not include the averaged inequality or the final rate. -/
def EntropyInputs : Prop :=
  ∀ {β : Type u} [Finite β] (G : Finset (Set β)), UnionClosed G →
    1 < G.card → (∀ x, ∃ A ∈ G, x ∈ A) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → (∀ x, t * frequency G x ≤ p) →
    ∃ (d : Experiment) (x : Exposure G t d) (A tail : ℝ), External G t d x A tail

private theorem finite_ground (input : EntropyInputs.{u}) [Finite α]
    (G : Finset (Set α)) (hu : UnionClosed G) (hn : 1 < G.card)
    (hc : ∀ x, ∃ A ∈ G, x ∈ A) (hnon : Nonempty α) :
    ∃ x, bound ≤ frequency G x := by
  let _ := Fintype.ofFinite α
  obtain ⟨x, _, hmax⟩ :=
    Finset.univ.exists_max_image (frequency G) (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty)
  refine ⟨x, frequency_of_rates ?_⟩
  intro t ht ht₁ htp
  have hall (y : α) : t * frequency G y ≤ p :=
    (mul_le_mul_of_nonneg_left (hmax y (Finset.mem_univ _)) ht.le).trans htp
  obtain ⟨d, expo, A, tail, h⟩ := input G hu hn hc t ht ht₁ hall
  have hg : G.Nonempty := Finset.card_pos.mp (by omega)
  exact entropy_rate ht (Real.log_pos (by exact_mod_cast hn)) (h.estimates hu hg)

section Incidence

variable (F : Finset (Set α))

/-- Patterns are subsets of the finite index set of members. -/
abbrev Pattern :=
  {s : Set F // s.Nonempty ∧ ∃ x : α, s = {A : F | x ∈ A.val}}

def representative (s : Pattern F) : α := s.property.2.choose

theorem representative_mem (s : Pattern F) (A : F) :
    representative F s ∈ A.val ↔ A ∈ s.val := by
  conv_rhs => rw [s.property.2.choose_spec]
  rfl

def trace (A : Set α) : Set (Pattern F) := representative F ⁻¹' A

def projected := F.image (trace F)

theorem projected_closed (hu : UnionClosed F) : UnionClosed (projected F) := by
  intro A hA D hD
  obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨D', hD', rfl⟩ := Finset.mem_image.mp hD
  exact Finset.mem_image.mpr ⟨A' ∪ D', hu A' hA' D' hD', Set.preimage_union⟩

theorem projected_full (s : Pattern F) : ∃ A ∈ projected F, s ∈ A := by
  obtain ⟨A, hA⟩ := s.property.1
  exact ⟨trace F A.val, Finset.mem_image_of_mem _ A.property, (representative_mem F s A).mpr hA⟩

private theorem trace_subset {A D : Set α} (ha : A ∈ F) (hd : D ∈ F)
    (h : trace F A ⊆ trace F D) : A ⊆ D := by
  intro x hx
  let s : Pattern F := ⟨{U : F | x ∈ U.val}, ⟨⟨A, ha⟩, hx⟩, x, rfl⟩
  have hsa : s ∈ trace F A := (representative_mem F s ⟨A, ha⟩).mpr hx
  exact (representative_mem F s ⟨D, hd⟩).mp (h hsa)

theorem trace_injective : Set.InjOn (trace F) (F : Set (Set α)) := by
  intro A hA D hD heq
  exact Set.Subset.antisymm (trace_subset F hA hD heq.subset)
    (trace_subset F hD hA heq.symm.subset)

theorem projected_card : (projected F).card = F.card :=
  Finset.card_image_of_injOn (trace_injective F)

theorem projected_frequency (s : Pattern F) :
    frequency (projected F) s = frequency F (representative F s) := by
  unfold frequency
  rw [projected_card]
  unfold projected
  rw [Finset.filter_image]
  have hi : Set.InjOn (trace F)
      (↑(F.filter (fun A => s ∈ trace F A)) : Set (Set α)) :=
    (trace_injective F).mono (fun _ ha => (Finset.mem_filter.mp ha).1)
  rw [Finset.card_image_of_injOn hi]
  rfl

end Incidence

/-- Conditional version of the theorem in the note, for arbitrary ground
sets. The analytic entropy estimates and the construction of the lower
scores are the remaining proof obligations. -/
theorem frequency_bound_of_entropy (input : EntropyInputs.{u})
    (F : Finset (Set α)) (hu : UnionClosed F) (hn : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ (701604297 : ℝ) / 1735355000 ≤ frequency F x := by
  obtain ⟨A, ha, x, hx⟩ := hn
  by_cases h : 1 < F.card
  · have hs : Nonempty (Pattern F) := ⟨⟨{U : F | x ∈ U.val}, ⟨⟨A, ha⟩, hx⟩, x, rfl⟩⟩
    obtain ⟨s, hfreq⟩ := finite_ground input (projected F) (projected_closed F hu)
      (by rwa [projected_card]) (projected_full F) hs
    obtain ⟨U, hU⟩ := s.property.1
    refine ⟨representative F s, ⟨U.val, U.property, (representative_mem F s U).mpr hU⟩, ?_⟩
    rwa [projected_frequency] at hfreq
  · have hpos : 0 < F.card := Finset.card_pos.mpr ⟨A, ha⟩
    obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
    rw [Finset.mem_singleton] at ha
    subst D
    refine ⟨x, ⟨A, Finset.mem_singleton_self _, hx⟩, ?_⟩
    norm_num [frequency, Finset.filter_singleton, hx]

/-- The decimal form of the bound, under the same hypothesis. -/
theorem frequency_gt_of_entropy (input : EntropyInputs.{u})
    (F : Finset (Set α)) (hu : UnionClosed F) (hn : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ (4043 : ℝ) / 10000 < frequency F x := by
  obtain ⟨x, hx, h⟩ := frequency_bound_of_entropy input F hu hn
  exact ⟨x, hx, lt_of_lt_of_le (by norm_num) h⟩

end Frequency344
