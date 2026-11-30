import CardinalityElevenReplayNine0Orbit54Part0
import CardinalityElevenReplayNine0Orbit54Part1
import CardinalityElevenReplayNine0Orbit54Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK54 : ∀ b∈cardinalityElevenReplayNine0Wires54, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix54 42 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires54,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK54Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK54Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK54Part2 b h

end UnionClosedBoundary.FiniteMask
