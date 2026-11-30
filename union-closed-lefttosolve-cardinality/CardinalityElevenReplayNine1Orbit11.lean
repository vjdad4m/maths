import CardinalityElevenReplayNine1Orbit11Part0
import CardinalityElevenReplayNine1Orbit11Part1
import CardinalityElevenReplayNine1Orbit11Part2
import CardinalityElevenReplayNine1Orbit11Part3
import CardinalityElevenReplayNine1Orbit11Part4
import CardinalityElevenReplayNine1Orbit11Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK11 : ∀ b∈cardinalityElevenReplayNine1Wires11, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix11 563 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires11,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK11Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK11Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK11Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK11Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK11Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK11Part5 b h

end UnionClosedBoundary.FiniteMask
