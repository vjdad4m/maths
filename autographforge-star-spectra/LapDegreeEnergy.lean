import LapDegreeWitness

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degreeVec_energy (c : V) :
    (G.degree c:ℝ)*((G.degree c:ℝ)+1)^2 ≤ degreeVec G c ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ degreeVec G c) := by
  let d : ℝ := G.degree c
  let f := degreeVec G c
  let w := degreeWeight G c
  have row : (∑ i,w c i)=d*(d+1)^2 := degreeWeight_row G c
  have wc (i : V) : w i c=w c i := degreeWeight_symm G c i
  have hcc : w c c=0 := by simp [w,degreeWeight]
  have col : (∑ i∈univ.erase c,w i c)=d*(d+1)^2 := by
    rw [←row,←sum_erase_add univ (fun i=>w c i) (mem_univ c)]
    simp [wc,hcc]
  have point (i : V) : w i c ≤ ∑ j,w i j := by
    apply single_le_sum _ (mem_univ c)
    intro j _
    unfold w degreeWeight
    split
    · positivity
    · exact le_rfl
  have low : 2*(d*(d+1)^2) ≤ ∑ i,∑ j,w i j := by
    calc
      _ = (∑ i∈univ.erase c,w i c)+(∑ j,w c j) := by rw [col,row]; ring
      _ ≤ (∑ i∈univ.erase c,∑ j,w i j)+(∑ j,w c j) :=
          add_le_add (sum_le_sum (fun i _=>point i)) le_rfl
      _ = _ := sum_erase_add univ (fun i=>∑ j,w i j) (mem_univ c)
  change d*(d+1)^2 ≤ f ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ f)
  rw [← Matrix.toLinearMap₂'_apply',G.lapMatrix_toLinearMap₂' ℝ]
  change d*(d+1)^2 ≤ (∑ i,∑ j,w i j)/2
  nlinarith only [low]

#print axioms degreeVec_energy
end LapComplement
