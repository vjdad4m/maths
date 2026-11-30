import CardinalityElevenReplayNine1Orbit49Part0
import CardinalityElevenReplayNine1Orbit49Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK49 : ∀ b∈cardinalityElevenReplayNine1Wires49, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix49 546 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires49,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine1OrbitOK49Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK49Part1 b h

end UnionClosedBoundary.FiniteMask
