import CardinalityElevenReplayNine1Orbit2Part0
import CardinalityElevenReplayNine1Orbit2Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK2 : ∀ b∈cardinalityElevenReplayNine1Wires2, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix2 1537 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires2,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine1OrbitOK2Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK2Part1 b h

end UnionClosedBoundary.FiniteMask
