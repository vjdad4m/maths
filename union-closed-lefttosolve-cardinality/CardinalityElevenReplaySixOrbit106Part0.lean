import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires106_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix106 524 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK106Part0 : ∀ b∈cardinalityElevenReplaySixWires106_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix106 524 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
