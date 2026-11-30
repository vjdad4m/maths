import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires70_1, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix70 193 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK70Part1 : ∀ b∈cardinalityElevenReplaySixWires70_1, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix70 193 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
