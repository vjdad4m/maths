import CardinalityElevenReplayNine1Orbit13Part0
import CardinalityElevenReplayNine1Orbit13Part1
import CardinalityElevenReplayNine1Orbit13Part2
import CardinalityElevenReplayNine1Orbit13Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK13 : ∀ b∈cardinalityElevenReplayNine1Wires13, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix13 531 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires13,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK13Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK13Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK13Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK13Part3 b h

end UnionClosedBoundary.FiniteMask
