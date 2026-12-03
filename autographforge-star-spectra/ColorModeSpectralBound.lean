import ColorModeDiagonal
import Mathlib.Tactic.LinearCombination

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem colorMode_lap_aggregate {k : ℕ} (c : G.Coloring (Fin k)) (x : V→ℝ) (s : ℝ)
    (ub : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (k:ℝ)*((k:ℝ)-1)*(x ⬝ᵥ ((G.degMatrix ℝ).mulVec x))+
      (k:ℝ)*(x ⬝ᵥ ((G.adjMatrix ℝ).mulVec x)) ≤ s*((k:ℝ)*((k:ℝ)-1)*(x ⬝ᵥ x)) := by
  let f := colorVector c x
  have sums (i : Fin k) := rayleigh_bound _ s (G.isHermitian_lapMatrix (R:=ℝ)) ub (f i)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ)=>sums i)
  simp only [f,SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,sum_sub_distrib,
    ←Finset.mul_sum,colorVector_degree_sum,colorVector_adjacency_sum,colorVector_norm_sum] at h
  simpa only [neg_mul,sub_neg_eq_add] using h

theorem colorable_bound_times_colors_minus_one {k : ℕ} (c : G.Coloring (Fin k)) (kn : 1<k)
    (a s : ℝ) (rt : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    (k:ℝ)*a≤((k:ℝ)-1)*s := by
  obtain ⟨x,act,nx⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp rt
  have e := colorMode_lap_aggregate G c x s ub
  have d := lap_num_nonneg G x
  rw [act,dotProduct_smul] at e
  rw [SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,act,dotProduct_smul] at d
  simp only [smul_eq_mul] at e d
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have km : 0≤(k:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast kn.le)
  have xx := dot_self_pos_of_ne nx
  have dh : a*(x ⬝ᵥ x)≤x ⬝ᵥ ((G.degMatrix ℝ).mulVec x) := by linarith only [d]
  have dd := mul_le_mul_of_nonneg_left dh (mul_nonneg kp.le km)
  apply le_of_mul_le_mul_right _ (mul_pos kp xx)
  linear_combination e + dd

#print axioms colorable_bound_times_colors_minus_one
end LapComplement
