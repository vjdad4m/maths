import CardinalityElevenReplayNine0Orbit10Part0
import CardinalityElevenReplayNine0Orbit10Part1
import CardinalityElevenReplayNine0Orbit10Part2
import CardinalityElevenReplayNine0Orbit10Part3
import CardinalityElevenReplayNine0Orbit10Part4
import CardinalityElevenReplayNine0Orbit10Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK10 : ∀ b∈cardinalityElevenReplayNine0Wires10, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix10 113 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires10,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK10Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK10Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK10Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK10Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK10Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK10Part5 b h

end UnionClosedBoundary.FiniteMask
