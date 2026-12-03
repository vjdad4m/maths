import SignlessLaplacianEnergy

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_rayleigh_cap (d : ℕ) (cap : ∀ i,G.degree i≤d) (f : V→ℝ) :
    f ⬝ᵥ ((G.degMatrix ℝ).mulVec f) ≤ (d:ℝ)*(f ⬝ᵥ f) := by
  rw [dotProduct_mulVec_degMatrix]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have x : (G.degree i:ℝ)≤d := by exact_mod_cast cap i
  calc
    _ = (G.degree i:ℝ)*(f i)^2 := by ring
    _ ≤ (d:ℝ)*(f i)^2 := mul_le_mul_of_nonneg_right x (sq_nonneg _)
    _ = _ := by ring

theorem adjacency_abs_le_degree_cap (d : ℕ) (cap : ∀ i,G.degree i≤d) {a : ℝ}
    (r : (G.adjMatrix ℝ).charpoly.IsRoot a) : |a|≤d := by
  obtain ⟨f,act,ne⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp r
  have pos := dot_self_pos_of_ne ne
  have deg := degree_rayleigh_cap G d cap f
  have lap := lap_num_nonneg G f
  have sl := signless_num_nonneg G f
  rw [SimpleGraph.lapMatrix,Matrix.sub_mulVec,dotProduct_sub,act,dotProduct_smul] at lap
  rw [Matrix.add_mulVec,dotProduct_add,act,dotProduct_smul] at sl
  change 0≤f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)-a*(f ⬝ᵥ f) at lap
  change 0≤f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)+a*(f ⬝ᵥ f) at sl
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [deg,sl]
  · apply le_of_mul_le_mul_right _ pos
    linarith only [deg,lap]

theorem lap_root_le_two_degree_cap (d : ℕ) (cap : ∀ i,G.degree i≤d) {a : ℝ}
    (r : (G.lapMatrix ℝ).charpoly.IsRoot a) : a≤2*(d:ℝ) := by
  obtain ⟨f,act,ne⟩ := (root_iff_nonzero_vector (G.lapMatrix ℝ) a).mp r
  have pos := dot_self_pos_of_ne ne
  have deg := degree_rayleigh_cap G d cap f
  have sl := signless_num_nonneg G f
  have eq := congrArg (fun z : V→ℝ=>f ⬝ᵥ z) act
  rw [SimpleGraph.lapMatrix,Matrix.sub_mulVec,dotProduct_sub,dotProduct_smul] at eq
  rw [Matrix.add_mulVec,dotProduct_add] at sl
  change f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)-f ⬝ᵥ ((G.adjMatrix ℝ).mulVec f)=a*(f ⬝ᵥ f) at eq
  apply le_of_mul_le_mul_right _ pos
  linarith only [deg,sl,eq]

#print axioms lap_root_le_two_degree_cap
end LapComplement
