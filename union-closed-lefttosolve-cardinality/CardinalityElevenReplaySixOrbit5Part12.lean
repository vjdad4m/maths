import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires5_12, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix5 199 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK5Part12 : ∀ b∈cardinalityElevenReplaySixWires5_12, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix5 199 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
