import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires28_8, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix28 457 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK28Part8 : ∀ b∈cardinalityElevenReplaySixWires28_8, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix28 457 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
