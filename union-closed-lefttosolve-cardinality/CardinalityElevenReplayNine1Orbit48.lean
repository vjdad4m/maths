import CardinalityElevenReplayNine1Orbit48Part0
import CardinalityElevenReplayNine1Orbit48Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK48 : ∀ b∈cardinalityElevenReplayNine1Wires48, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix48 42 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires48,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine1OrbitOK48Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK48Part1 b h

end UnionClosedBoundary.FiniteMask
