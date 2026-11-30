import CardinalityElevenReplayNine0Orbit14Part0
import CardinalityElevenReplayNine0Orbit14Part1
import CardinalityElevenReplayNine0Orbit14Part2
import CardinalityElevenReplayNine0Orbit14Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK14 : ∀ b∈cardinalityElevenReplayNine0Wires14, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix14 1685 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires14,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK14Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK14Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK14Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK14Part3 b h

end UnionClosedBoundary.FiniteMask
