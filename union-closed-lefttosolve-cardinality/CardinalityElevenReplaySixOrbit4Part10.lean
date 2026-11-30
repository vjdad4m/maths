import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires4_10, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix4 195 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK4Part10 : ∀ b∈cardinalityElevenReplaySixWires4_10, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix4 195 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
