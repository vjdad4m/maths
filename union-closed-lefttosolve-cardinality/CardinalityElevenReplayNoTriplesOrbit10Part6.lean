import CardinalityElevenReplayNoTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNoTriplesWires10_6, orbitChoiceSorted cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix10 402 b := by
  decide +kernel

theorem cardinalityElevenReplayNoTriplesOrbitOK10Part6 : ∀ b∈cardinalityElevenReplayNoTriplesWires10_6, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix10 402 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
