import CardinalityElevenReplayNine1Orbit31Part0
import CardinalityElevenReplayNine1Orbit31Part1
import CardinalityElevenReplayNine1Orbit31Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK31 : ∀ b∈cardinalityElevenReplayNine1Wires31, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix31 11 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires31,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK31Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK31Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK31Part2 b h

end UnionClosedBoundary.FiniteMask
