import CardinalityElevenReplayNine0Orbit42Part0
import CardinalityElevenReplayNine0Orbit42Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK42 : ∀ b∈cardinalityElevenReplayNine0Wires42, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix42 200 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires42,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK42Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK42Part1 b h

end UnionClosedBoundary.FiniteMask
