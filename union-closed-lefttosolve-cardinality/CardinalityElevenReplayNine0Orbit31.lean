import CardinalityElevenReplayNine0Orbit31Part0
import CardinalityElevenReplayNine0Orbit31Part1
import CardinalityElevenReplayNine0Orbit31Part2
import CardinalityElevenReplayNine0Orbit31Part3
import CardinalityElevenReplayNine0Orbit31Part4
import CardinalityElevenReplayNine0Orbit31Part5
import CardinalityElevenReplayNine0Orbit31Part6
import CardinalityElevenReplayNine0Orbit31Part7
import CardinalityElevenReplayNine0Orbit31Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK31 : ∀ b∈cardinalityElevenReplayNine0Wires31, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix31 57 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires31,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK31Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK31Part8 b h

end UnionClosedBoundary.FiniteMask
