import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires36_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix36 1600 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK36Part0 : ∀ b∈cardinalityElevenReplaySixWires36_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix36 1600 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
