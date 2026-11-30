import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires95_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix95 324 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK95Part0 : ∀ b∈cardinalityElevenReplaySixWires95_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix95 324 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
