import CardinalityElevenReplayNine1Orbit5Part0
import CardinalityElevenReplayNine1Orbit5Part1
import CardinalityElevenReplayNine1Orbit5Part2
import CardinalityElevenReplayNine1Orbit5Part3
import CardinalityElevenReplayNine1Orbit5Part4
import CardinalityElevenReplayNine1Orbit5Part5
import CardinalityElevenReplayNine1Orbit5Part6
import CardinalityElevenReplayNine1Orbit5Part7
import CardinalityElevenReplayNine1Orbit5Part8
import CardinalityElevenReplayNine1Orbit5Part9
import CardinalityElevenReplayNine1Orbit5Part10
import CardinalityElevenReplayNine1Orbit5Part11
import CardinalityElevenReplayNine1Orbit5Part12
import CardinalityElevenReplayNine1Orbit5Part13
import CardinalityElevenReplayNine1Orbit5Part14
import CardinalityElevenReplayNine1Orbit5Part15

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK5 : ∀ b∈cardinalityElevenReplayNine1Wires5, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix5 519 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires5,List.mem_append] at h
  rcases h with (((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK5Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part5 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part6 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part7 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part8 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part9 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part10 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part11 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part12 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part13 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part14 b h
  · exact cardinalityElevenReplayNine1OrbitOK5Part15 b h

end UnionClosedBoundary.FiniteMask
