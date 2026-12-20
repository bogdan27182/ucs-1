import Frequency344.Balance
import Frequency344.Cost

/-! The entropy balance for a random row. The entropies, the costs and the
correction A are the actual ones. The chain rule, the law of the nodes and the
cost inequality (4.1) are proved. -/

noncomputable section
namespace Frequency344
open Finset
open scoped Classical

/-- The data supplied by the estimates on the scores. A coordinate is an index of R or of M. -/
structure Scores (r s : ℕ) where
  table : Fin r ⊕ Fin s → Public r → Table
  marked : Fin r ⊕ Fin s → Public r → ℝ
  unmarked : Fin r ⊕ Fin s → Public r → ℝ
  tail : ℝ

namespace Rows
variable {Ω α : Type*} [Fintype Ω] {r s : ℕ}

/-- The coordinates read before the given one. -/
def before (R : Fin r → α) (M : Fin s → α) (a : Public r) : Fin r ⊕ Fin s → Set α
  | .inl i => prefixOf R M a.1 (a.1.symm i)
  | .inr k => prefixOf R M a.1 (r + k)

/-- The node of a coordinate. -/
def nodeOf (a : Public r) : Fin r ⊕ Fin s → Node
  | .inl i => (a.2 (a.1.symm i)).node
  | .inr _ => .middle

/-- The cost 𝒦_i. -/
def costOf (m : Rows Ω α) (R : Fin r → α) (M : Fin s → α) (a : Public r) : Fin r ⊕ Fin s → ℝ
  | .inl i => m.costR (a.2 (a.1.symm i)) (before R M a (.inl i)) (R i)
  | .inr k => m.costM (before R M a (.inr k)) (M k)

/-- The entropy e_i and the cost 𝒦_i with the supplied scores. -/
def entryOf (m : Rows Ω α) (R : Fin r → α) (M : Fin s → α) (x : Scores r s)
    (i : Fin r ⊕ Fin s) (a : Public r) : Entry where
  table := x.table i a
  entropy := m.ent (before R M a i) (Sum.elim R M i)
  marked := x.marked i a
  unmarked := x.unmarked i a
  khat := m.costOf R M a i

/-- What is assumed about the scores: the bounds on the intervals, the upper bound
of Lemma 2.1 and the tail estimate of Proposition 2.3. -/
structure Inputs (m : Rows Ω α) (R : Fin r → α) (M : Fin s → α) (cap : ℝ) (x : Scores r s) : Prop where
  node : ∀ i a, (x.table i a).node = nodeOf a i
  supported : ∀ i a, (m.entryOf R M x i a).supported
  upper : ∑ i, avg Public.prob (fun a => (m.entryOf R M x i a).score) + x.tail ≤
    B * (m.unionH - m.rowH) + (cap - m.rowH) / 2
  tailBound : ρ * m.tailH + γ * m.correctionA ≤ x.tail

variable {m : Rows Ω α} {R : Fin r → α} {M : Fin s → α} {cap : ℝ} {x : Scores r s}

theorem node_law (h : m.Inputs R M cap x) (i : Fin r ⊕ Fin s) :
    ClockLaw Public.prob fun a => (m.entryOf R M x i a).table.node := by
  have e (a : Public r) : (m.entryOf R M x i a).table.node = nodeOf a i := h.node i a
  simp only [e]
  cases i with
  | inr k => exact .inl fun _ => rfl
  | inl i =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := clock_integrals
    have t (j : Node) : mass Public.prob (fun a : Public r => nodeOf (s := s) a (.inl i)) j =
        ∑ l : Stage, l.weight * if l.node = j then 1 else 0 :=
      public_weight i fun l => if l.node = j then 1 else 0
    refine .inr ⟨?_, ?_, ?_, ?_⟩
    · rw [t, h₁, sum_stage]
      simp [Stage.node, Stage.weight]
    · rw [t, h₂, sum_stage]
      simp [Stage.node, Stage.weight]
    · rw [t, h₃, sum_stage]
      simp [Stage.node, Stage.weight]
    · rw [t, h₄, sum_stage]
      simp [Stage.node, Stage.weight]

/-- The experiment of Section 2 with its public choices. -/
def experiment (h : m.Inputs R M cap x) : Experiment where
  Coord := Fin r ⊕ Fin s
  Outcome := Public r
  prob := Public.prob
  entry := m.entryOf R M x
  nonneg := Public.prob_nonneg
  totalMass := public_total
  law := node_law h

private theorem by_position (a : Public r) (f : Set α → α → Stage → ℝ) (g : Set α → α → ℝ) :
    (∑ i : Fin r, f (before R M a (.inl i)) (R i) (a.2 (a.1.symm i))) +
      ∑ k : Fin s, g (before R M a (.inr k)) (M k) =
    (∑ k : Fin r, f (prefixOf R M a.1 k) (R (a.1 k)) (a.2 k)) +
      ∑ k : Fin s, g (prefixOf R M a.1 (r + k)) (M k) := by
  congr 1
  rw [← Equiv.sum_comp a.1]
  simp only [before, Equiv.symm_apply_apply]

/-- All the estimates used in the balance, with the cost inequality now proved. -/
theorem estimates (all : Set.range R ∪ Set.range M = m.V) (hp : ∀ i, m.prob i ≤ p)
    (top : m.unionH ≤ cap) (h : m.Inputs R M cap x) :
    Estimates (experiment h) m.rowH m.unionH cap m.tailH m.correctionA x.tail where
  supported := h.supported
  chain a := by
    refine Eq.trans ?_ (core_entropy (m := m) all a.1)
    change ∑ i : Fin r ⊕ Fin s, (m.entryOf R M x i a).entropy = _
    rw [Fintype.sum_sum_type]
    exact by_position a (fun S i _ => m.ent S i) fun S i => m.ent S i
  support := top
  resampling := h.upper
  cost := by
    refine le_trans (le_of_eq ?_) (cost (m := m) all hp)
    change ∑ i : Fin r ⊕ Fin s, ∑ a : Public r, a.prob * (m.entryOf R M x i a).correction = _
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, Fintype.sum_sum_type]
    congr 1
    exact by_position a (fun S i l => c * m.ent S i - m.costR l S i)
      fun S i => c * m.ent S i - m.costM S i
  tailBound := h.tailBound

end Rows
end Frequency344
