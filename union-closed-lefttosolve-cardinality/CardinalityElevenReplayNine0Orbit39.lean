import CardinalityElevenReplayNine0Orbit39Part0
import CardinalityElevenReplayNine0Orbit39Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK39 : ∀ b∈cardinalityElevenReplayNine0Wires39, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix39 67 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires39,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK39Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK39Part1 b h

end UnionClosedBoundary.FiniteMask
