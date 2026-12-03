import DagSevenFastSwapBits4

open DagPathSquare
namespace DagSeven
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2600000

theorem fast_swap_4_action (m : Mask) (miss : graph m 4 5=false) :
    graph (fastSwapMask m 4)=rename (graph m) (swapAdjacent 4) := by
  have zero : m.val.testBit 14=false := miss
  funext a b
  fin_cases a <;> fin_cases b
  · exact rfl
  · exact fast_swap_4_bit_0 m.val
  · exact fast_swap_4_bit_1 m.val
  · exact fast_swap_4_bit_3 m.val
  · exact fast_swap_4_bit_6 m.val
  · exact fast_swap_4_bit_10 m.val
  · exact fast_swap_4_bit_15 m.val
  · exact rfl
  · exact rfl
  · exact fast_swap_4_bit_2 m.val
  · exact fast_swap_4_bit_4 m.val
  · exact fast_swap_4_bit_7 m.val
  · exact fast_swap_4_bit_11 m.val
  · exact fast_swap_4_bit_16 m.val
  · exact rfl
  · exact rfl
  · exact rfl
  · exact fast_swap_4_bit_5 m.val
  · exact fast_swap_4_bit_8 m.val
  · exact fast_swap_4_bit_12 m.val
  · exact fast_swap_4_bit_17 m.val
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact fast_swap_4_bit_9 m.val
  · exact fast_swap_4_bit_13 m.val
  · exact fast_swap_4_bit_18 m.val
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact (fast_swap_4_bit_14 m.val).trans zero
  · exact fast_swap_4_bit_19 m.val
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact zero.symm
  · exact rfl
  · exact fast_swap_4_bit_20 m.val
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

#print axioms fast_swap_4_action
end DagSeven
