import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires44_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix44 770 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK44Part0 : ∀ b∈cardinalityElevenReplaySixWires44_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix44 770 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
