import BipartiteTwoModeForms
import BipartiteTwoModeScalar

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem quad_bound_from_modes (A : Matrix V V ℝ)
    (x y : V→ℝ) (d a b s : ℝ)
    (h : ∀ w : V→ℝ, w ⬝ᵥ (A.mulVec w)≤s*(w ⬝ᵥ w))
    (nx : x ⬝ᵥ x=1) (ny : y ⬝ᵥ y=1) (orth : x ⬝ᵥ y=0) (orth' : y ⬝ᵥ x=0)
    (xx : x ⬝ᵥ (A.mulVec x)=d-a) (yy : y ⬝ᵥ (A.mulVec y)=d+a)
    (xy : x ⬝ᵥ (A.mulVec y)=b) (yx : y ⬝ᵥ (A.mulVec x)=b) :
    d+Real.sqrt (a^2+b^2)≤s := by
  apply two_mode_upper
  intro t u
  have q := h (t • x + u • y)
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul] at q
  simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
     xx,yy,xy,yx,nx,ny,orth,orth',smul_eq_mul] at q
  have e : (d-a)*t^2+2*b*t*u+(d+a)*u^2 =
      t*(t*(d-a)+u*b)+u*(t*b+u*(d+a)) := by ring
  have f : s*(t^2+u^2) = s*(t*(t*1+u*0)+u*(t*0+u*1)) := by ring
  rw [e,f]
  exact q

/-- The two-mode bound for any nonzero adjacency eigenvalue of a bipartite graph.
For a Perron mode this improves the one-vector degree-average bound. -/
theorem bipartite_two_mode_compression (c : G.Coloring (Fin 2)) (x : V→ℝ) (a s : ℝ)
    (an : a≠0) (hn : x ⬝ᵥ x=1) (hx : (G.adjMatrix ℝ).mulVec x=a • x)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s) :
    modeDegree G x + Real.sqrt (a^2+(modeDegreeImbalance G c x)^2) ≤ s := by
  obtain ⟨y,sy,ortho,rev,xx,yy,xy,yx,_⟩ := bipartite_modes G c x a an hn hx
  exact quad_bound_from_modes _ x y _ a _ s
    (rayleigh_bound _ s (G.isHermitian_lapMatrix (R:=ℝ)) ub) hn sy ortho rev xx yy xy yx

#print axioms bipartite_two_mode_compression
end LapComplement
