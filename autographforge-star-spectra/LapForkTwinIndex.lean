import LapPairedForkGraph

open Matrix
namespace LapComplement

def forkIndexClass : Fin 5 → ℕ := ![0,1,1,3,4]

theorem fork_equal_distinct_indices (i j : Fin 5) :
    i≠j → forkIndexClass i=forkIndexClass j → shortPair i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms fork_equal_distinct_indices
end LapComplement
