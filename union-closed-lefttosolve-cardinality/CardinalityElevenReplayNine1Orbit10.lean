import CardinalityElevenReplayNine1Orbit10Part0
import CardinalityElevenReplayNine1Orbit10Part1
import CardinalityElevenReplayNine1Orbit10Part2
import CardinalityElevenReplayNine1Orbit10Part3
import CardinalityElevenReplayNine1Orbit10Part4
import CardinalityElevenReplayNine1Orbit10Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK10 : ∀ b∈cardinalityElevenReplayNine1Wires10, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix10 51 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires10,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK10Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK10Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK10Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK10Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK10Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK10Part5 b h

end UnionClosedBoundary.FiniteMask
