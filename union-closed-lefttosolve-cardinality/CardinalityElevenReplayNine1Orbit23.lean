import CardinalityElevenReplayNine1Orbit23Part0
import CardinalityElevenReplayNine1Orbit23Part1
import CardinalityElevenReplayNine1Orbit23Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK23 : ∀ b∈cardinalityElevenReplayNine1Wires23, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix23 1036 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires23,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK23Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK23Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK23Part2 b h

end UnionClosedBoundary.FiniteMask
