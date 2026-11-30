import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires16_3, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix16 325 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK16Part3 : ∀ b∈cardinalityElevenReplaySixWires16_3, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix16 325 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
