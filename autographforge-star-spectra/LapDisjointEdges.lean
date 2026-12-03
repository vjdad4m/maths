import RankOneEigenShift
import Mathlib.Combinatorics.SimpleGraph.Operations

open Matrix SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem disjoint_sup_degree (h : Disjoint G H) (i : V) :
    (G ⊔ H).degree i=G.degree i+H.degree i := by
  rw [←card_neighborFinset_eq_degree,neighborFinset_sup_of_disjoint (v := i) (G₁ := G) (G₂ := H) h,card_disjUnion]
  simp only [card_neighborFinset_eq_degree]

theorem lap_disjoint_sup (h : Disjoint G H) :
    (G ⊔ H).lapMatrix ℝ=G.lapMatrix ℝ+H.lapMatrix ℝ := by
  ext i j
  have none : ¬(G.Adj i j ∧ H.Adj i j) := by
    intro both
    have q : (G ⊓ H).Adj i j := both
    rw [disjoint_iff.mp h] at q
    exact q
  have sup_iff : (G ⊔ H).Adj i j ↔ G.Adj i j ∨ H.Adj i j := Iff.rfl
  simp only [SimpleGraph.lapMatrix,degMatrix,Matrix.sub_apply,Matrix.diagonal_apply,
    adjMatrix_apply,Matrix.add_apply,sup_iff,disjoint_sup_degree G H h,Nat.cast_add]
  by_cases eq : i=j <;> by_cases g : G.Adj i j <;> by_cases hh : H.Adj i j
  all_goals first | exact False.elim (none ⟨g,hh⟩) | simp [eq,g,hh]

#print axioms lap_disjoint_sup
end LapComplement
