import BipartiteTwoModeForms

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem color_degree_affine (c : V→Fin 2)
    (reg : ∀ i j,c i=c j → G.degree i=G.degree j) :
    ∃ p q : ℝ, ∀ i,(G.degree i:ℝ)=p+q*colorSign c i := by
  classical
  have const (v : Fin 2) : ∃ d : ℕ, ∀ i,c i=v → G.degree i=d := by
    by_cases h : ∃ i,c i=v
    · obtain ⟨j,hj⟩ := h
      exact ⟨G.degree j,fun i hi=>reg i j (hi.trans hj.symm)⟩
    · exact ⟨0,fun i hi=>(h ⟨i,hi⟩).elim⟩
  obtain ⟨r,hr⟩ := const 0
  obtain ⟨s,hs⟩ := const 1
  refine ⟨((r:ℝ)+s)/2,((r:ℝ)-s)/2,fun i=>?_⟩
  have cases : c i=0 ∨ c i=1 := by
    have H (v : Fin 2) : v=0 ∨ v=1 := by fin_cases v <;> decide
    exact H (c i)
  rcases cases with h|h
  · rw [hr i h]
    simp only [colorSign,if_pos h]
    ring
  · have ne : c i≠0 := by rw [h]; decide
    rw [hs i h]
    simp only [colorSign,if_neg ne]
    ring

theorem affine_degree_actions (c : V→Fin 2) (x : V→ℝ) (p q : ℝ)
    (deg : ∀ i,(G.degree i:ℝ)=p+q*colorSign c i) :
    let y : V→ℝ := fun i=>colorSign c i*x i
    (G.degMatrix ℝ).mulVec x=p • x+q • y ∧
    (G.degMatrix ℝ).mulVec y=q • x+p • y := by
  let y : V→ℝ := fun i=>colorSign c i*x i
  change (G.degMatrix ℝ).mulVec x=p • x+q • y ∧
    (G.degMatrix ℝ).mulVec y=q • x+p • y
  constructor
  · funext i
    simp only [degMatrix_mulVec_apply,deg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,y]
    ring
  · funext i
    simp only [degMatrix_mulVec_apply,deg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,y]
    linear_combination (q*x i)*colorSign_sq c i

end LapComplement
