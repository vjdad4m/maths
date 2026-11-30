import CardinalityElevenReplayNine0Orbit13Part0
import CardinalityElevenReplayNine0Orbit13Part1
import CardinalityElevenReplayNine0Orbit13Part2
import CardinalityElevenReplayNine0Orbit13Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK13 : ∀ b∈cardinalityElevenReplayNine0Wires13, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix13 181 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires13,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK13Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK13Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK13Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK13Part3 b h

end UnionClosedBoundary.FiniteMask
