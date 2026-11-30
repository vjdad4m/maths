import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires37_4, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix37 579 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK37Part4 : ∀ b∈cardinalityElevenReplaySixWires37_4, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix37 579 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
