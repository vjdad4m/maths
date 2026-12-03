import BipartiteTwoModeInvariant
import BipartiteTwoModeCoordinate

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem two_mode_graph_actions (c : G.Coloring (Fin 2)) (x : V→ℝ) (a : ℝ)
    (an : a≠0) (hn : x ⬝ᵥ x=1) (hx : (G.adjMatrix ℝ).mulVec x=a • x)
    (reg : ∀ i j,c i=c j → G.degree i=G.degree j) :
    let y : V→ℝ := fun i=>colorSign c i*x i
    let d := modeDegree G x
    let b := modeDegreeImbalance G c x
    (G.lapMatrix ℝ).mulVec x=(d-a) • x+b • y ∧
    (G.lapMatrix ℝ).mulVec y=b • x+(d+a) • y := by
  obtain ⟨y,_,orth,_,_,_,_,_,hy⟩ := bipartite_modes G c x a an hn hx
  obtain ⟨p,q,deg⟩ := color_degree_affine G c reg
  obtain ⟨dx,dy⟩ := affine_degree_actions G c x p q deg
  rw [←hy] at dx dy
  have pe : modeDegree G x=p := by
    unfold modeDegree
    rw [dx,dotProduct_add,dotProduct_smul,dotProduct_smul,hn,orth]
    simp only [smul_eq_mul,mul_one,mul_zero,add_zero]
  have qe : modeDegreeImbalance G c x=q := by
    unfold modeDegreeImbalance
    rw [←hy,dy,dotProduct_add,dotProduct_smul,dotProduct_smul,hn,orth]
    simp only [smul_eq_mul,mul_one,mul_zero,add_zero]
  have ay := signed_mode_act G c x hx
  rw [←hy] at ay
  dsimp only
  rw [←hy,pe,qe]
  constructor
  · rw [SimpleGraph.lapMatrix,sub_mulVec,dx,hx]
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rw [SimpleGraph.lapMatrix,sub_mulVec,dy,ay]
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem two_mode_invariant_eigen (A : Matrix V V ℝ) (x y : V→ℝ) (d a b : ℝ)
    (hx : A.mulVec x=(d-a) • x+b • y) (hy : A.mulVec y=b • x+(d+a) • y) :
    let k := Real.sqrt (a^2+b^2)
    let z := b • x+(k+a) • y
    A.mulVec z=(d+k) • z := by
  let k := Real.sqrt (a^2+b^2)
  change A.mulVec (b • x+(k+a) • y)=(d+k) • (b • x+(k+a) • y)
  rw [mulVec_add,mulVec_smul,mulVec_smul,hx,hy]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have kk : k^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  linear_combination -(y i)*kk

end LapComplement
