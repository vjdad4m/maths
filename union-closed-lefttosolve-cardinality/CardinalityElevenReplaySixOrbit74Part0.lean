import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires74_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix74 896 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK74Part0 : ∀ b∈cardinalityElevenReplaySixWires74_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix74 896 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
