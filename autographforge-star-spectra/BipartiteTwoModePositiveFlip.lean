import BipartiteSignlessTransfer

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem two_mode_flip_pos (c : V→Fin 2) (x : V→ℝ) (a b k : ℝ)
    (ap : 0<a) (xp : ∀ i,0<x i) (st : |b|<k)
    (i : V) :
    let y : V→ℝ := fun i=>colorSign c i*x i
    let z : V→ℝ := b • x+(k+a) • y
    0 < colorSign c i*z i := by
  let y : V→ℝ := fun i=>colorSign c i*x i
  let z : V→ℝ := b • x+(k+a) • y
  let w : V→ℝ := fun i=>colorSign c i*z i
  change 0<w i
  have e : w i=(k+a+b*colorSign c i)*x i := by
    change colorSign c i*((b • x+(k+a) • y) i)=_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,y]
    linear_combination ((k+a)*x i)*colorSign_sq c i
  rw [e]
  apply mul_pos _ (xp i)
  have h := abs_lt.mp st
  unfold colorSign
  split <;> linarith

theorem positive_flip_greatest (c : G.Coloring (Fin 2)) [Nonempty V] (z : V→ℝ) (s : ℝ)
    (act : (G.lapMatrix ℝ).mulVec z=s • z)
    (wp : ∀ i,0<colorSign c i*z i) :
    IsGreatest {t : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot t} s := by
  let w : V→ℝ := fun i=>colorSign c i*z i
  have wa : ((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec w=s • w := by
    funext i
    change ((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec (fun i=>colorSign c i*z i) i =
      s*(colorSign c i*z i)
    rw [signed_signless_action G c z i,act]
    change colorSign c i*(s*z i)=s*(colorSign c i*z i)
    ring
  obtain ⟨i⟩ := ‹Nonempty V›
  have nz : z≠0 := by
    intro e
    have w0 : w i=0 := by simp only [w,e,Pi.zero_apply,mul_zero]
    exact (wp i).ne' w0
  exact ⟨(root_iff_nonzero_vector _ _).mpr ⟨z,act,nz⟩,
    fun t rt=>signless_positive_mode_lap_bound G c w _ wp wa t rt⟩

end LapComplement
