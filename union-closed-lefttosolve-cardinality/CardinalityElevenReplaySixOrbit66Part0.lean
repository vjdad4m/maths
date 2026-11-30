import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires66_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix66 133 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK66Part0 : ∀ b∈cardinalityElevenReplaySixWires66_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix66 133 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
