import CardinalityElevenReplayNine0Orbit9Part0
import CardinalityElevenReplayNine0Orbit9Part1
import CardinalityElevenReplayNine0Orbit9Part2
import CardinalityElevenReplayNine0Orbit9Part3
import CardinalityElevenReplayNine0Orbit9Part4
import CardinalityElevenReplayNine0Orbit9Part5
import CardinalityElevenReplayNine0Orbit9Part6
import CardinalityElevenReplayNine0Orbit9Part7
import CardinalityElevenReplayNine0Orbit9Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK9 : ∀ b∈cardinalityElevenReplayNine0Wires9, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix9 115 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires9,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK9Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK9Part8 b h

end UnionClosedBoundary.FiniteMask
