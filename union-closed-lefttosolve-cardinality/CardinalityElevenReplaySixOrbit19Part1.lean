import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires19_1, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix19 269 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK19Part1 : ∀ b∈cardinalityElevenReplaySixWires19_1, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix19 269 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
