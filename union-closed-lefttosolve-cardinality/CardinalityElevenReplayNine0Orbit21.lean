import CardinalityElevenReplayNine0Orbit21Part0
import CardinalityElevenReplayNine0Orbit21Part1
import CardinalityElevenReplayNine0Orbit21Part2
import CardinalityElevenReplayNine0Orbit21Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK21 : ∀ b∈cardinalityElevenReplayNine0Wires21, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix21 213 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires21,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK21Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK21Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK21Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK21Part3 b h

end UnionClosedBoundary.FiniteMask
