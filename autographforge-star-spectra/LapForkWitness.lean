import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

open Finset Matrix SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

def forwardFork (i j : Fin 5) : Prop :=
  (i.val=0 ∧ (j.val=1 ∨ j.val=2 ∨ j.val=3)) ∨ (i.val=3 ∧ j.val=4)

def forkGraph : SimpleGraph (Fin 5) where
  Adj i j := forwardFork i j ∨ forwardFork j i
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i; fin_cases i <;> norm_num [forwardFork]⟩

instance : DecidableRel forkGraph.Adj := by
  intro i j
  unfold forkGraph forwardFork
  infer_instance

def forkVec : Fin 5→ℝ := ![6,-2,-2,-3,1]

theorem forkVec_norm : forkVec ⬝ᵥ forkVec=54 := by
  norm_num [dotProduct,Fin.sum_univ_succ,forkVec]

theorem forkVec_energy : forkVec ⬝ᵥ (forkGraph.lapMatrix ℝ *ᵥ forkVec)=225 := by
  rw [←Matrix.toLinearMap₂'_apply',forkGraph.lapMatrix_toLinearMap₂' ℝ]
  norm_num [Fin.sum_univ_succ,forkVec,forkGraph,forwardFork,Fin.val_succ]

#print axioms forkVec_energy
#print axioms forkVec_norm
end LapComplement
