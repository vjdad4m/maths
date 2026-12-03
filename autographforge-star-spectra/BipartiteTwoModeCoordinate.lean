import BipartiteTwoModeDegree

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signed_mode_act (c : G.Coloring (Fin 2)) (x : V→ℝ) {a : ℝ}
    (hx : (G.adjMatrix ℝ).mulVec x=a • x) :
    (G.adjMatrix ℝ).mulVec (fun i=>colorSign c i*x i)=(-a) • (fun i=>colorSign c i*x i) := by
  funext i
  change (G.adjMatrix ℝ).mulVec (fun i=>colorSign c i*x i) i=(-a)*(colorSign c i*x i)
  rw [signed_adj_action G c x i]
  have hi := congrFun hx i
  change (G.adjMatrix ℝ).mulVec x i=a*x i at hi
  rw [hi]
  ring

theorem two_mode_degree_equation (c : G.Coloring (Fin 2)) (x : V→ℝ) {a s b t : ℝ}
    (hx : (G.adjMatrix ℝ).mulVec x=a • x)
    (e : (G.lapMatrix ℝ).mulVec
          (b • x+t • (fun i=>colorSign c i*x i))=s • (b • x+t • (fun i=>colorSign c i*x i)))
    (i : V) (nz : x i≠0) :
    (G.degree i:ℝ)*(b+t*colorSign c i)=s*(b+t*colorSign c i)+a*(b-t*colorSign c i) := by
  rw [SimpleGraph.lapMatrix,sub_mulVec] at e
  simp only [mulVec_add,mulVec_smul,hx,signed_mode_act G c x hx] at e
  have ei := congrFun e i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,degMatrix_mulVec_apply] at ei
  apply mul_right_cancel₀ nz
  linear_combination ei

end LapComplement
