import CardinalityElevenReplayNoTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNoTriplesWires6_15, orbitChoiceSorted cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix6 51 b := by
  decide +kernel

theorem cardinalityElevenReplayNoTriplesOrbitOK6Part15 : ∀ b∈cardinalityElevenReplayNoTriplesWires6_15, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix6 51 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
