import SignlessLaplacianEnergy

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem scalar_signless_zero (a n d : ℝ) (sl : 0≤d+a*n)
    (ub : d-a*n≤(-2*a)*n) : d+a*n=0 := by linarith only [sl,ub]

theorem signless_zero_from_exact_bound (f : V→ℝ) (a : ℝ)
    (act : (G.adjMatrix ℝ).mulVec f=a • f)
    (bound : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤ -2*a) :
    f ⬝ᵥ (((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec f)=0 := by
  have sl := signless_num_nonneg G f
  have ub := rayleigh_bound _ (-2*a) (G.isHermitian_lapMatrix (R:=ℝ)) bound f
  rw [Matrix.add_mulVec,dotProduct_add,act,dotProduct_smul] at sl ⊢
  rw [SimpleGraph.lapMatrix,Matrix.sub_mulVec,dotProduct_sub,act,dotProduct_smul] at ub
  change 0≤f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)+a*(f ⬝ᵥ f) at sl
  change f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)-a*(f ⬝ᵥ f)≤(-2*a)*(f ⬝ᵥ f) at ub
  change f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)+a*(f ⬝ᵥ f)=0
  exact scalar_signless_zero a (f ⬝ᵥ f) _ sl ub
#print axioms signless_zero_from_exact_bound
end LapComplement
