import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires0_1, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix0 67 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK0Part1 : ∀ b∈cardinalityElevenReplaySixWires0_1, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix0 67 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
