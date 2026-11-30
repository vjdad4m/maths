import CardinalityElevenReplayNine1Orbit30Part0
import CardinalityElevenReplayNine1Orbit30Part1
import CardinalityElevenReplayNine1Orbit30Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK30 : ∀ b∈cardinalityElevenReplayNine1Wires30, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix30 536 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires30,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK30Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK30Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK30Part2 b h

end UnionClosedBoundary.FiniteMask
