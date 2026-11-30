import CardinalityElevenReplayNine0Orbit5Part0
import CardinalityElevenReplayNine0Orbit5Part1
import CardinalityElevenReplayNine0Orbit5Part2
import CardinalityElevenReplayNine0Orbit5Part3
import CardinalityElevenReplayNine0Orbit5Part4
import CardinalityElevenReplayNine0Orbit5Part5
import CardinalityElevenReplayNine0Orbit5Part6
import CardinalityElevenReplayNine0Orbit5Part7
import CardinalityElevenReplayNine0Orbit5Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK5 : ∀ b∈cardinalityElevenReplayNine0Wires5, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix5 103 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires5,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK5Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK5Part8 b h

end UnionClosedBoundary.FiniteMask
