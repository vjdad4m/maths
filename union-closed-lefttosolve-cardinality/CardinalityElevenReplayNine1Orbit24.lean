import CardinalityElevenReplayNine1Orbit24Part0
import CardinalityElevenReplayNine1Orbit24Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine1OrbitOK24 : ∀ b∈cardinalityElevenReplayNine1Wires24, orbitChoiceValid cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Fix24 1029 b := by
  intro b h
  simp only [cardinalityElevenReplayNine1Wires24,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine1OrbitOK24Part0 b h
  · exact cardinalityElevenReplayNine1OrbitOK24Part1 b h

end UnionClosedBoundary.FiniteMask
