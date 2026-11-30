import CardinalityElevenReplayNine1Orbit37Part0
import CardinalityElevenReplayNine1Orbit37Part1
import CardinalityElevenReplayNine1Orbit37Part2
import CardinalityElevenReplayNine1Orbit37Part3
import CardinalityElevenReplayNine1Orbit37Part4
import CardinalityElevenReplayNine1Orbit37Part5
import CardinalityElevenReplayNine1Orbit37Part6
import CardinalityElevenReplayNine1Orbit37Part7
import CardinalityElevenReplayNine1Orbit37Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK37 : ∀ b∈cardinalityElevenReplayNine1Wires37, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix37 537 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires37,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine1OrbitOK37Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part1 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part2 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part3 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part4 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part5 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part6 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part7 b h
  · exact cardinalityElevenReplayNine1OrbitOK37Part8 b h

end UnionClosedBoundary.FiniteMask
