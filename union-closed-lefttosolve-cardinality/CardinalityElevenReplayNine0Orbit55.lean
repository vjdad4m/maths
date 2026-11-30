import CardinalityElevenReplayNine0Orbit55Part0
import CardinalityElevenReplayNine0Orbit55Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK55 : ∀ b∈cardinalityElevenReplayNine0Wires55, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix55 104 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires55,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK55Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK55Part1 b h

end UnionClosedBoundary.FiniteMask
