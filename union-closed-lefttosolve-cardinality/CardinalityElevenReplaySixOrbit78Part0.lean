import CardinalityElevenReplaySixData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplaySixWires78_0, orbitChoiceSorted cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix78 131 b := by
  decide +kernel

theorem cardinalityElevenReplaySixOrbitOK78Part0 : ∀ b∈cardinalityElevenReplaySixWires78_0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix78 131 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
