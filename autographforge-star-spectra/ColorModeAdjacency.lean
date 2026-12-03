import ColorModeCoefficients
import SignlessLaplacianEnergy
import BipartiteColorSigns

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def colorVector {k : ℕ} (c : V→Fin k) (x : V→ℝ) (i : Fin k) (v : V) : ℝ :=
  colorMode (c v) i*x v

theorem colorVector_pair_sum {k : ℕ} (c : V→Fin k) (x : V→ℝ) (u v : V) :
    (∑ i,colorVector c x i u*colorVector c x i v) =
      (if c u=c v then (k:ℝ)*((k:ℝ)-1) else -(k:ℝ))*(x u*x v) := by
  have e (i : Fin k) : colorVector c x i u*colorVector c x i v =
      (colorMode (c u) i*colorMode (c v) i)*(x u*x v) := by unfold colorVector; ring
  simp only [e,←sum_mul,colorMode_prod_sum]

theorem colorVector_adjacency_sum {k : ℕ} (c : G.Coloring (Fin k)) (x : V→ℝ) :
    (∑ i, colorVector c x i ⬝ᵥ ((G.adjMatrix ℝ).mulVec (colorVector c x i))) =
      -(k:ℝ)*(x ⬝ᵥ ((G.adjMatrix ℝ).mulVec x)) := by
  simp only [dotProduct,adjMatrix_mulVec_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [colorVector_pair_sum,if_neg (c.valid ((G.mem_neighborFinset u v).mp hv))]
end LapComplement
