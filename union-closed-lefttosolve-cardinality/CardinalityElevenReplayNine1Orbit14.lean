import CardinalityElevenReplayNine1Orbit14Part0
import CardinalityElevenReplayNine1Orbit14Part1
import CardinalityElevenReplayNine1Orbit14Part2
import CardinalityElevenReplayNine1Orbit14Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK14 : ∀ b∈cardinalityElevenReplayNine1Wires14, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix14 561 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires14,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK14Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK14Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK14Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK14Part3 b h

end UnionClosedBoundary.FiniteMask
