import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires1_6, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix1 193 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK1Part6 : ∀ b∈cardinalityElevenReplaySixWires1_6, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix1 193 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
