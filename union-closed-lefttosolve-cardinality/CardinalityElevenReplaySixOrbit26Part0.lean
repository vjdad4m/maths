import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires26_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix26 25 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK26Part0 : ∀ b∈cardinalityElevenReplaySixWires26_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix26 25 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
