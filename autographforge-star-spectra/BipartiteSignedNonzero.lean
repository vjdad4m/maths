import BipartiteColorSigns

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signedAdj_nonzero (c : V→Fin 2) {f : V→ℝ} (ne : f≠0) :
    (fun j=>colorSign c j*f j)≠0 := by
  intro eq
  apply ne
  funext i
  have h := congrFun eq i
  change colorSign c i*f i=0 at h
  have z : colorSign c i≠0 := by
    intro qq
    have p := colorSign_sq c i
    rw [qq,zero_mul] at p
    norm_num at p
  exact (mul_eq_zero.mp h).resolve_left z

end LapComplement
