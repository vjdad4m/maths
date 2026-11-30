import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires7_6, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix7 71 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK7Part6 : ∀ b∈cardinalityElevenReplaySixWires7_6, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix7 71 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
