import BipartiteSignedAdj
import PositiveModeSpectralBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signed_signless_action (c : G.Coloring (Fin 2)) (x : V→ℝ) (i : V) :
    ((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec (fun j=>colorSign c j*x j) i =
      colorSign c i*((G.lapMatrix ℝ).mulVec x i) := by
  rw [add_mulVec,SimpleGraph.lapMatrix,sub_mulVec]
  simp only [Pi.add_apply,Pi.sub_apply,degMatrix_mulVec_apply,signed_adj_action G c x i]
  ring

theorem lap_root_signless (c : G.Coloring (Fin 2)) {a : ℝ}
    (root : (G.lapMatrix ℝ).charpoly.IsRoot a) :
    ((G.degMatrix ℝ)+(G.adjMatrix ℝ)).charpoly.IsRoot a := by
  obtain ⟨x,hx,nx⟩ := (root_iff_nonzero_vector (G.lapMatrix ℝ) a).mp root
  refine (root_iff_nonzero_vector _ a).mpr ⟨fun i=>colorSign c i*x i,?_,signedAdj_nonzero c nx⟩
  funext i
  rw [signed_signless_action G c x i]
  have hi := congrFun hx i
  change (G.lapMatrix ℝ).mulVec x i=a*x i at hi
  rw [hi]
  change colorSign c i*(a*x i)=a*(colorSign c i*x i)
  ring

theorem signless_positive_mode_lap_bound (c : G.Coloring (Fin 2)) (w : V→ℝ) (s : ℝ)
    (wp : ∀ i,0<w i) (act : ((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec w=s • w)
    (t : ℝ) (rt : (G.lapMatrix ℝ).charpoly.IsRoot t) : t≤s := by
  apply (le_abs_self t).trans
  apply positive_mode_root_bound _ w s t _ wp act (lap_root_signless G c rt)
  intro i j
  apply add_nonneg
  · rw [SimpleGraph.degMatrix,Matrix.diagonal_apply]
    split <;> positivity
  · rw [SimpleGraph.adjMatrix_apply]
    split <;> norm_num

#print axioms signless_positive_mode_lap_bound
end LapComplement
