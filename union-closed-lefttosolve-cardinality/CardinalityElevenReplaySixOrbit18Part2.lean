import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires18_2, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix18 837 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK18Part2 : ∀ b∈cardinalityElevenReplaySixWires18_2, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix18 837 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
