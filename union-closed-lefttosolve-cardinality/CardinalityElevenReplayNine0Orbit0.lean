import CardinalityElevenReplayNine0Orbit0Part0
import CardinalityElevenReplayNine0Orbit0Part1
import CardinalityElevenReplayNine0Orbit0Part2
import CardinalityElevenReplayNine0Orbit0Part3
import CardinalityElevenReplayNine0Orbit0Part4
import CardinalityElevenReplayNine0Orbit0Part5
import CardinalityElevenReplayNine0Orbit0Part6
import CardinalityElevenReplayNine0Orbit0Part7
import CardinalityElevenReplayNine0Orbit0Part8
import CardinalityElevenReplayNine0Orbit0Part9
import CardinalityElevenReplayNine0Orbit0Part10
import CardinalityElevenReplayNine0Orbit0Part11

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK0 : ∀ b∈cardinalityElevenReplayNine0Wires0, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix0 7 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires0,List.mem_append] at h
  rcases h with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK0Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part8 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part9 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part10 b h
  · exact cardinalityElevenReplayNine0OrbitOK0Part11 b h

end UnionClosedBoundary.FiniteMask
