import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires35_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix35 704 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK35Part0 : ∀ b∈cardinalityElevenReplaySixWires35_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix35 704 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
