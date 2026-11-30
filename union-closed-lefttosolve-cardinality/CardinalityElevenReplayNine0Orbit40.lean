import CardinalityElevenReplayNine0Orbit40Part0
import CardinalityElevenReplayNine0Orbit40Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK40 : ∀ b∈cardinalityElevenReplayNine0Wires40, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix40 11 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires40,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK40Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK40Part1 b h

end UnionClosedBoundary.FiniteMask
