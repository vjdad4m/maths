import CardinalityElevenReplayNine0Orbit1Part0
import CardinalityElevenReplayNine0Orbit1Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK1 : ∀ b∈cardinalityElevenReplayNine0Wires1, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix1 1537 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires1,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK1Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK1Part1 b h

end UnionClosedBoundary.FiniteMask
