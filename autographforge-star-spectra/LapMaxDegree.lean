import RealMatrixRayleighBound
import LapDegreeEnergy

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Every upper bound for the Laplacian spectrum is at least degree+1
at each vertex of positive degree. The test vector is supported on that
vertex and its neighbors. -/
theorem degree_succ_le_lap_bound (c : V) (positive : 0 < G.degree c) (s : ℝ)
    (bound : ∀ a : ℝ, (G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (G.degree c:ℝ)+1 ≤ s := by
  let d : ℝ := G.degree c
  let f := degreeVec G c
  have energy : d*(d+1)^2 ≤ f ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ f) := degreeVec_energy G c
  have norm : f ⬝ᵥ f=d^2+d := norm_degreeVec G c
  have up := rayleigh_bound _ s (G.isHermitian_lapMatrix (R:=ℝ)) bound f
  rw [norm] at up
  have dpos : 0<d := Nat.cast_pos.mpr positive
  have z : 0<d^2+d := by positivity
  apply (le_of_mul_le_mul_right ?_ z : d+1≤s)
  calc
    (d+1)*(d^2+d)=d*(d+1)^2 := by ring
    _ ≤ _ := energy.trans up

#print axioms degree_succ_le_lap_bound
end LapComplement
