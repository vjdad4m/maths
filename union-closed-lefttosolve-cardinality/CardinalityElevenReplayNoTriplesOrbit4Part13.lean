import CardinalityElevenReplayNoTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNoTriplesWires4_13, orbitChoiceSorted cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix4 113 b := by
  decide +kernel

theorem cardinalityElevenReplayNoTriplesOrbitOK4Part13 : ∀ b∈cardinalityElevenReplayNoTriplesWires4_13, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix4 113 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
