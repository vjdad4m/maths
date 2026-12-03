import BipartiteColorSigns
import SignlessLaplacianEnergy
import BipartiteSignedNonzero

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signed_adj_action (c : G.Coloring (Fin 2)) (f : V→ℝ) (i : V) :
    (G.adjMatrix ℝ).mulVec (fun j=>colorSign c j*f j) i=
      -(colorSign c i)*((G.adjMatrix ℝ).mulVec f i) := by
  simp only [adjMatrix_mulVec_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [colorSign_adjacency G c ((G.mem_neighborFinset i j).mp hj)]

#print axioms signed_adj_action
end LapComplement
