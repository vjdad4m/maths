import CardinalityElevenReplayNoTriplesOrbit10Part0
import CardinalityElevenReplayNoTriplesOrbit10Part1
import CardinalityElevenReplayNoTriplesOrbit10Part2
import CardinalityElevenReplayNoTriplesOrbit10Part3
import CardinalityElevenReplayNoTriplesOrbit10Part4
import CardinalityElevenReplayNoTriplesOrbit10Part5
import CardinalityElevenReplayNoTriplesOrbit10Part6
import CardinalityElevenReplayNoTriplesOrbit10Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesOrbitOK10 : ∀ b∈cardinalityElevenReplayNoTriplesWires10, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix10 402 b := by
  intro b h
  simp only [cardinalityElevenReplayNoTriplesWires10,List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part0 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part1 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part2 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part3 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part4 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part5 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part6 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK10Part7 b h

end UnionClosedBoundary.FiniteMask
