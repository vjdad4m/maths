import SignlessLaplacianEnergy

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem scalar_neg_two_bound (a s n d : ℝ) (pos : 0<n)
    (sl : 0≤d+a*n) (ub : d-a*n≤s*n) : -2*a≤s := by
  apply le_of_mul_le_mul_right _ pos
  linarith only [sl,ub]

/-- Every Laplacian spectral upper bound is at least negative twice any
adjacency eigenvalue, even without bipartiteness. -/
theorem neg_two_adj_root_le_lap_bound {a : ℝ} (r : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (s : ℝ) (bound : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    -2*a≤s := by
  obtain ⟨f,act,ne⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp r
  have pos := dot_self_pos_of_ne ne
  have sl := signless_num_nonneg G f
  rw [Matrix.add_mulVec,dotProduct_add,act,dotProduct_smul] at sl
  have ub := rayleigh_bound _ s (G.isHermitian_lapMatrix (R:=ℝ)) bound f
  rw [SimpleGraph.lapMatrix,Matrix.sub_mulVec,dotProduct_sub,act,dotProduct_smul] at ub
  change 0≤f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)+a*(f ⬝ᵥ f) at sl
  change f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)-a*(f ⬝ᵥ f)≤s*(f ⬝ᵥ f) at ub
  exact scalar_neg_two_bound a s (f ⬝ᵥ f) _ pos sl ub

#print axioms neg_two_adj_root_le_lap_bound
end LapComplement
