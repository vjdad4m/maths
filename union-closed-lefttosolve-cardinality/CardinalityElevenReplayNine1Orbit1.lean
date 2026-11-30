import CardinalityElevenReplayNine1Orbit1Part0
import CardinalityElevenReplayNine1Orbit1Part1
import CardinalityElevenReplayNine1Orbit1Part2
import CardinalityElevenReplayNine1Orbit1Part3
import CardinalityElevenReplayNine1Orbit1Part4
import CardinalityElevenReplayNine1Orbit1Part5
import CardinalityElevenReplayNine1Orbit1Part6
import CardinalityElevenReplayNine1Orbit1Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK1 : ∀ b∈cardinalityElevenReplayNine1Wires1, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix1 515 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires1,List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK1Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part5 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part6 b h
  · exact cardinalityElevenReplayNine1OrbitOK1Part7 b h

end UnionClosedBoundary.FiniteMask
