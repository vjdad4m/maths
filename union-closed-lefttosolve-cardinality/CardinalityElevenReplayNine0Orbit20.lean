import CardinalityElevenReplayNine0Orbit20Part0
import CardinalityElevenReplayNine0Orbit20Part1
import CardinalityElevenReplayNine0Orbit20Part2
import CardinalityElevenReplayNine0Orbit20Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK20 : ∀ b∈cardinalityElevenReplayNine0Wires20, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix20 85 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires20,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK20Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK20Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK20Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK20Part3 b h

end UnionClosedBoundary.FiniteMask
