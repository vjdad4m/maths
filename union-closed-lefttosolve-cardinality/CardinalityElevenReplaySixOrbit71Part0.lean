import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires71_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix71 13 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK71Part0 : ∀ b∈cardinalityElevenReplaySixWires71_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix71 13 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
