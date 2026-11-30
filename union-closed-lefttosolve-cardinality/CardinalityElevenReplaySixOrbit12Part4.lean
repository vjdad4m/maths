import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires12_4, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix12 841 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK12Part4 : ∀ b∈cardinalityElevenReplaySixWires12_4, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix12 841 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
