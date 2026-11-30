import CardinalityElevenReplayNine1Orbit32Part0
import CardinalityElevenReplayNine1Orbit32Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK32 : ∀ b∈cardinalityElevenReplayNine1Wires32, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix32 56 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires32,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine1OrbitOK32Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK32Part1 b h

end UnionClosedBoundary.FiniteMask
