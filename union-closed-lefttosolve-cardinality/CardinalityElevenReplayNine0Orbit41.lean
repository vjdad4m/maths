import CardinalityElevenReplayNine0Orbit41Part0
import CardinalityElevenReplayNine0Orbit41Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK41 : ∀ b∈cardinalityElevenReplayNine0Wires41, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix41 88 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires41,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK41Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK41Part1 b h

end UnionClosedBoundary.FiniteMask
