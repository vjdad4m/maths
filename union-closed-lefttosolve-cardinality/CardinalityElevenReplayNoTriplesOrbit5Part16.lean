import CardinalityElevenReplayNoTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNoTriplesWires5_16, orbitChoiceSorted cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix5 115 b := by
  decide +kernel

theorem cardinalityElevenReplayNoTriplesOrbitOK5Part16 : ∀ b∈cardinalityElevenReplayNoTriplesWires5_16, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix5 115 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
