import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires11_5, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix11 331 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK11Part5 : ∀ b∈cardinalityElevenReplaySixWires11_5, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix11 331 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
