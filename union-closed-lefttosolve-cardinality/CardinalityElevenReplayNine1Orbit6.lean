import CardinalityElevenReplayNine1Orbit6Part0
import CardinalityElevenReplayNine1Orbit6Part1
import CardinalityElevenReplayNine1Orbit6Part2
import CardinalityElevenReplayNine1Orbit6Part3
import CardinalityElevenReplayNine1Orbit6Part4
import CardinalityElevenReplayNine1Orbit6Part5
import CardinalityElevenReplayNine1Orbit6Part6
import CardinalityElevenReplayNine1Orbit6Part7
import CardinalityElevenReplayNine1Orbit6Part8
import CardinalityElevenReplayNine1Orbit6Part9

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK6 : ∀ b∈cardinalityElevenReplayNine1Wires6, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix6 15 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires6,List.mem_append] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK6Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part5 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part6 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part7 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part8 b h
  · exact cardinalityElevenReplayNine1OrbitOK6Part9 b h

end UnionClosedBoundary.FiniteMask
