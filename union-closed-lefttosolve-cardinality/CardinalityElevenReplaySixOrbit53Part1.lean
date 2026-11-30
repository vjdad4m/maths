import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires53_1, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix53 326 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK53Part1 : ∀ b∈cardinalityElevenReplaySixWires53_1, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix53 326 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
