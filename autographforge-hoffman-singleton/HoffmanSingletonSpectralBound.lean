import HoffmanSingletonStructure

open Finset Matrix Polynomial SimpleGraph
namespace HoffmanSingleton
open LapComplement
set_option linter.unusedSimpArgs false

theorem hof_const (checks : ∀ u v,common u v=expected u v) (i : Vertex) :
    (graph.adjMatrix ℝ).mulVec (fun _=>1) i=7 := by
  rw [adjMatrix_mulVec_apply,Finset.sum_const,card_neighborFinset_eq_degree,hof_regular checks i]
  norm_num

theorem hof_root_list (checks : ∀ u v,common u v=expected u v)
    (a : ℝ) (rt : (graph.adjMatrix ℝ).charpoly.IsRoot a) :
    a=7 ∨ a=2 ∨ a= -3 := by
  rcases moore_root_equation (graph.adjMatrix ℝ) 7 a (graph.isSymm_adjMatrix (α:=ℝ))
      (hof_const checks) (by rw [show (7:ℝ)-1=6 by norm_num]; exact hof_moore_matrix checks) rt with r|r
  · exact Or.inl r
  · have eq : (a-2)*(a+3)=0 := by linear_combination r
    exact Or.inr ((mul_eq_zero.mp eq).imp (fun h=>by linarith) (fun h=>by linarith))

theorem hof_radius (checks : ∀ u v,common u v=expected u v) :
    (graph.adjMatrix ℝ).charpoly.IsRoot 7 ∧
      ∀ a : ℝ,(graph.adjMatrix ℝ).charpoly.IsRoot a → |a|≤7 := by
  refine ⟨?_,fun a rt=>?_⟩
  · norm_cast
    exact regular_degree_is_adj_root graph (hof_regular checks)
  · rcases hof_root_list checks a rt with r|r|r <;> rw [r] <;> norm_num

theorem hof_degree_action (checks : ∀ u v,common u v=expected u v) (z : Vertex→ℝ) :
    (graph.degMatrix ℝ).mulVec z=(7:ℝ) • z := by
  funext i
  rw [degMatrix_mulVec_apply, hof_regular checks i]
  rfl

theorem hof_lap_root_shift (checks : ∀ u v,common u v=expected u v) (s : ℝ) :
    (graph.lapMatrix ℝ).charpoly.IsRoot s ↔ (graph.adjMatrix ℝ).charpoly.IsRoot (7-s) := by
  rw [root_iff_nonzero_vector,root_iff_nonzero_vector]
  constructor
  · rintro ⟨z,act,nz⟩
    refine ⟨z,?_,nz⟩
    rw [SimpleGraph.lapMatrix,sub_mulVec,hof_degree_action checks z] at act
    calc
      _ = (7:ℝ) • z-((7:ℝ) • z-(graph.adjMatrix ℝ).mulVec z) := (sub_sub_cancel _ _).symm
      _ = (7-s) • z := by rw [act,sub_smul]
  · rintro ⟨z,act,nz⟩
    refine ⟨z,?_,nz⟩
    rw [SimpleGraph.lapMatrix,sub_mulVec,hof_degree_action checks z,act,sub_smul,sub_sub_cancel]

theorem hof_lap_upper (checks : ∀ u v,common u v=expected u v)
    (s : ℝ) (rt : (graph.lapMatrix ℝ).charpoly.IsRoot s) : s≤10 := by
  rcases hof_root_list checks (7-s) ((hof_lap_root_shift checks s).mp rt) with r|r|r <;> linarith

#print axioms hof_lap_upper
end HoffmanSingleton
