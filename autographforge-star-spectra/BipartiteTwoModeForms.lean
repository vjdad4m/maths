import BipartiteTwoModeDegree

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bipartite_modes (c : G.Coloring (Fin 2)) (x : V→ℝ) (a : ℝ)
    (an : a≠0) (hn : x ⬝ᵥ x=1) (hx : (G.adjMatrix ℝ).mulVec x=a • x) :
    ∃ y : V→ℝ, y ⬝ᵥ y=1 ∧ x ⬝ᵥ y=0 ∧ y ⬝ᵥ x=0 ∧
      x ⬝ᵥ ((G.lapMatrix ℝ).mulVec x)=modeDegree G x-a ∧
      y ⬝ᵥ ((G.lapMatrix ℝ).mulVec y)=modeDegree G x+a ∧
      x ⬝ᵥ ((G.lapMatrix ℝ).mulVec y)=modeDegreeImbalance G c x ∧
      y ⬝ᵥ ((G.lapMatrix ℝ).mulVec x)=modeDegreeImbalance G c x ∧
      y=(fun i=>colorSign c i*x i) := by
  let y : V→ℝ := fun i=>colorSign c i*x i
  have hy : (G.adjMatrix ℝ).mulVec y=(-a) • y := by
    funext i
    change (G.adjMatrix ℝ).mulVec (fun i=>colorSign c i*x i) i=(-a)*(colorSign c i*x i)
    rw [signed_adj_action G c x i]
    have hi := congrFun hx i
    change (G.adjMatrix ℝ).mulVec x i=a*x i at hi
    rw [hi]
    ring
  have sy := signed_mode_norm c x
  change y ⬝ᵥ y=x ⬝ᵥ x at sy
  rw [hn] at sy
  have az : a≠ -a := by
    intro e
    apply an
    linarith
  have ortho := dot_orthogonal_of_distinct_eigen _ (G.isSymm_adjMatrix (α:=ℝ)) x y az hx hy
  have rev : y ⬝ᵥ x=0 := by rw [dotProduct_comm,ortho]
  have dy := signed_mode_degree G c x
  change y ⬝ᵥ ((G.degMatrix ℝ).mulVec y)=modeDegree G x at dy
  have xx : x ⬝ᵥ ((G.lapMatrix ℝ).mulVec x)=modeDegree G x-a := by
    rw [SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,hx,dotProduct_smul,hn]
    simp only [modeDegree,smul_eq_mul,mul_one]
  have yy : y ⬝ᵥ ((G.lapMatrix ℝ).mulVec y)=modeDegree G x+a := by
    rw [SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,hy,dotProduct_smul,sy,dy]
    simp only [smul_eq_mul,mul_one,sub_neg_eq_add]
  have xy : x ⬝ᵥ ((G.lapMatrix ℝ).mulVec y)=modeDegreeImbalance G c x := by
    rw [SimpleGraph.lapMatrix,sub_mulVec,dotProduct_sub,hy,dotProduct_smul,ortho]
    simp only [modeDegreeImbalance,y,smul_eq_mul,mul_zero,sub_zero]
  have yx : y ⬝ᵥ ((G.lapMatrix ℝ).mulVec x)=modeDegreeImbalance G c x := by
    have H := Matrix.dotProduct_transpose_mulVec (G.lapMatrix ℝ) x y
    rw [G.isSymm_lapMatrix ℝ,xy] at H
    exact H.symm
  exact ⟨y,sy,ortho,rev,xx,yy,xy,yx,rfl⟩
end LapComplement
