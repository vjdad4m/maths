import CardinalityElevenReplayNine1Orbit28Part0
import CardinalityElevenReplayNine1Orbit28Part1
import CardinalityElevenReplayNine1Orbit28Part2
import CardinalityElevenReplayNine1Orbit28Part3
import CardinalityElevenReplayNine1Orbit28Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK28 : ∀ b∈cardinalityElevenReplayNine1Wires28, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix28 25 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires28,List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK28Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK28Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK28Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK28Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK28Part4 b h

end UnionClosedBoundary.FiniteMask
