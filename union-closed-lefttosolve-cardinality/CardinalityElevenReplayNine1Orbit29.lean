import CardinalityElevenReplayNine1Orbit29Part0
import CardinalityElevenReplayNine1Orbit29Part1
import CardinalityElevenReplayNine1Orbit29Part2
import CardinalityElevenReplayNine1Orbit29Part3
import CardinalityElevenReplayNine1Orbit29Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK29 : ∀ b∈cardinalityElevenReplayNine1Wires29, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix29 521 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires29,List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK29Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK29Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK29Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK29Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK29Part4 b h

end UnionClosedBoundary.FiniteMask
