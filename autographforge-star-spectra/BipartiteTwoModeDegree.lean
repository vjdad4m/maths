import BipartiteSpectralReflection

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The diagonal degree average of a normalized adjacency mode. -/
def modeDegree (x : V→ℝ) : ℝ := x ⬝ᵥ ((G.degMatrix ℝ).mulVec x)

/-- Difference of the two squared-coordinate degree contributions. -/
def modeDegreeImbalance (c : V→Fin 2) (x : V→ℝ) : ℝ :=
  x ⬝ᵥ ((G.degMatrix ℝ).mulVec (fun i=>colorSign c i*x i))

theorem signed_mode_norm (c : V→Fin 2) (x : V→ℝ) :
    (fun i=>colorSign c i*x i) ⬝ᵥ (fun i=>colorSign c i*x i) = x ⬝ᵥ x := by
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  calc
    _ = (colorSign c i*colorSign c i)*(x i*x i) := by ring
    _ = _ := by rw [colorSign_sq,one_mul]

theorem signed_mode_degree (c : V→Fin 2) (x : V→ℝ) :
    modeDegree G (fun i=>colorSign c i*x i) = modeDegree G x := by
  unfold modeDegree
  rw [dotProduct_mulVec_degMatrix,dotProduct_mulVec_degMatrix]
  apply sum_congr rfl
  intro i _
  calc
    _ = (colorSign c i*colorSign c i)*((G.degree i:ℝ)*(x i*x i)) := by ring
    _ = _ := by rw [colorSign_sq,one_mul]; ring

end LapComplement
