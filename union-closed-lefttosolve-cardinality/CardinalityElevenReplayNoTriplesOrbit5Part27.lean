import CardinalityElevenReplayNoTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private theorem fast : ∀ b∈cardinalityElevenReplayNoTriplesWires5_27, orbitChoiceSorted cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix5 115 b := by
  decide +kernel

theorem cardinalityElevenReplayNoTriplesOrbitOK5Part27 : ∀ b∈cardinalityElevenReplayNoTriplesWires5_27, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix5 115 b := by
  intro b h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast b h)
end UnionClosedBoundary.FiniteMask
