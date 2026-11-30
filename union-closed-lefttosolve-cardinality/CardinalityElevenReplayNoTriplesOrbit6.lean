import CardinalityElevenReplayNoTriplesOrbit6Part0
import CardinalityElevenReplayNoTriplesOrbit6Part1
import CardinalityElevenReplayNoTriplesOrbit6Part2
import CardinalityElevenReplayNoTriplesOrbit6Part3
import CardinalityElevenReplayNoTriplesOrbit6Part4
import CardinalityElevenReplayNoTriplesOrbit6Part5
import CardinalityElevenReplayNoTriplesOrbit6Part6
import CardinalityElevenReplayNoTriplesOrbit6Part7
import CardinalityElevenReplayNoTriplesOrbit6Part8
import CardinalityElevenReplayNoTriplesOrbit6Part9
import CardinalityElevenReplayNoTriplesOrbit6Part10
import CardinalityElevenReplayNoTriplesOrbit6Part11
import CardinalityElevenReplayNoTriplesOrbit6Part12
import CardinalityElevenReplayNoTriplesOrbit6Part13
import CardinalityElevenReplayNoTriplesOrbit6Part14
import CardinalityElevenReplayNoTriplesOrbit6Part15
import CardinalityElevenReplayNoTriplesOrbit6Part16
import CardinalityElevenReplayNoTriplesOrbit6Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNoTriplesOrbitOK6 : ∀ b∈cardinalityElevenReplayNoTriplesWires6, orbitChoiceValid cardinalityElevenReplayNoTriplesShape cardinalityElevenReplayNoTriplesFix6 51 b := by
  intro b h
  simp only [cardinalityElevenReplayNoTriplesWires6,List.mem_append] at h
  rcases h with (((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part0 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part1 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part2 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part3 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part4 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part5 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part6 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part7 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part8 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part9 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part10 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part11 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part12 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part13 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part14 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part15 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part16 b h
  · exact cardinalityElevenReplayNoTriplesOrbitOK6Part17 b h

end UnionClosedBoundary.FiniteMask
