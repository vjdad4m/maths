import CardinalityElevenReplayNine1Orbit0Part0
import CardinalityElevenReplayNine1Orbit0Part1
import CardinalityElevenReplayNine1Orbit0Part2
import CardinalityElevenReplayNine1Orbit0Part3
import CardinalityElevenReplayNine1Orbit0Part4
import CardinalityElevenReplayNine1Orbit0Part5
import CardinalityElevenReplayNine1Orbit0Part6
import CardinalityElevenReplayNine1Orbit0Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK0 : ∀ b∈cardinalityElevenReplayNine1Wires0, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix0 7 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires0,List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK0Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part5 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part6 b h
  · exact cardinalityElevenReplayNine1OrbitOK0Part7 b h

end UnionClosedBoundary.FiniteMask
