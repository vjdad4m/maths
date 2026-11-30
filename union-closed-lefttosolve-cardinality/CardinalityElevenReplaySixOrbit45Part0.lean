import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires45_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix45 321 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK45Part0 : ∀ b∈cardinalityElevenReplaySixWires45_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix45 321 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
