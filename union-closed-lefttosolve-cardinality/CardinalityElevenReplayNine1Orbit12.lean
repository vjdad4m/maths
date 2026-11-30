import CardinalityElevenReplayNine1Orbit12Part0
import CardinalityElevenReplayNine1Orbit12Part1
import CardinalityElevenReplayNine1Orbit12Part2
import CardinalityElevenReplayNine1Orbit12Part3
import CardinalityElevenReplayNine1Orbit12Part4
import CardinalityElevenReplayNine1Orbit12Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK12 : ∀ b∈cardinalityElevenReplayNine1Wires12, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix12 1075 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires12,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK12Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK12Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK12Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK12Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK12Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK12Part5 b h

end UnionClosedBoundary.FiniteMask
