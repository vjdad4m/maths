import LapForkExtensions
import LapPairedForkGraph

namespace LapComplement

def nextForkPair (i j : Fin 5) : Prop :=
  (i=0 ∧ j=4) ∨ (i=1 ∧ j=3) ∨ (i=1 ∧ j=4) ∨ (i=2 ∧ j=3) ∨ (i=2 ∧ j=4)

instance : DecidableRel nextForkPair := by
  intro i j
  unfold nextForkPair
  infer_instance

theorem internal_extra_pair_cases (i j : Fin 5) :
    i≠j → ¬forkGraph.Adj i j → ¬shortPair i j → nextForkPair i j ∨ nextForkPair j i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms internal_extra_pair_cases
end LapComplement
