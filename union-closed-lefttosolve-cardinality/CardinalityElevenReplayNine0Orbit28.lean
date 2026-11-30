import CardinalityElevenReplayNine0Orbit28Part0
import CardinalityElevenReplayNine0Orbit28Part1
import CardinalityElevenReplayNine0Orbit28Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK28 : ∀ b∈cardinalityElevenReplayNine0Wires28, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix28 11 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires28,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK28Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK28Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK28Part2 b h

end UnionClosedBoundary.FiniteMask
