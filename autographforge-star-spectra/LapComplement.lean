import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset SimpleGraph Matrix
open scoped BigOperators
namespace LapComplement
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complementary graphs split the Laplacian of the complete graph. -/
theorem sum_eq (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.lapMatrix ℝ+Gᶜ.lapMatrix ℝ =
      Matrix.scalar V (Fintype.card V:ℝ) - (Matrix.of fun _ _=> (1:ℝ)) := by
  ext i j
  simp only [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,Matrix.add_apply,Matrix.sub_apply,
    Matrix.scalar_apply,Matrix.diagonal_apply,SimpleGraph.adjMatrix_apply,Matrix.of_apply]
  by_cases d : i=j
  · subst j
    have c := G.degree_compl i
    have q := G.degree_lt_card_verts i
    have h : G.degree i+Gᶜ.degree i+1=Fintype.card V := by omega
    have r : (G.degree i:ℝ)+(Gᶜ.degree i:ℝ)+1=(Fintype.card V:ℝ) := by exact_mod_cast h
    simp only [if_true,SimpleGraph.irrefl,if_false,sub_zero]
    linarith
  · by_cases e : G.Adj i j <;> simp [d,e,SimpleGraph.compl_adj]

/-- A zero-sum vector in the complement Laplacian's kernel is an
order-eigenvector of the original Laplacian. -/
theorem action {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (f : V→ℝ) (zero : ∑ i,f i=0) (ker : (Gᶜ.lapMatrix ℝ).mulVec f=0) :
    (G.lapMatrix ℝ).mulVec f=(Fintype.card V:ℝ) • f := by
  have q := congrArg (fun A : Matrix V V ℝ => A.mulVec f) (sum_eq G)
  rw [Matrix.add_mulVec,ker,add_zero,Matrix.sub_mulVec] at q
  rw [q]
  funext i
  rw [Pi.sub_apply,Matrix.scalar_apply,Matrix.mulVec_diagonal]
  change (Fintype.card V:ℝ)*f i -
      (∑ j,(1:ℝ)*f j) = (Fintype.card V:ℝ)*f i
  simp [zero]

#print axioms sum_eq
#print axioms action
end LapComplement
