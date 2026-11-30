import CardinalityElevenReplayNine0Orbit2Part0
import CardinalityElevenReplayNine0Orbit2Part1
import CardinalityElevenReplayNine0Orbit2Part2
import CardinalityElevenReplayNine0Orbit2Part3
import CardinalityElevenReplayNine0Orbit2Part4
import CardinalityElevenReplayNine0Orbit2Part5
import CardinalityElevenReplayNine0Orbit2Part6
import CardinalityElevenReplayNine0Orbit2Part7
import CardinalityElevenReplayNine0Orbit2Part8
import CardinalityElevenReplayNine0Orbit2Part9
import CardinalityElevenReplayNine0Orbit2Part10
import CardinalityElevenReplayNine0Orbit2Part11
import CardinalityElevenReplayNine0Orbit2Part12
import CardinalityElevenReplayNine0Orbit2Part13
import CardinalityElevenReplayNine0Orbit2Part14
import CardinalityElevenReplayNine0Orbit2Part15
import CardinalityElevenReplayNine0Orbit2Part16
import CardinalityElevenReplayNine0Orbit2Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK2 : ∀ b∈cardinalityElevenReplayNine0Wires2, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix2 15 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires2,List.mem_append] at h
  rcases h with (((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK2Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part8 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part9 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part10 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part11 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part12 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part13 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part14 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part15 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part16 b h
  · exact cardinalityElevenReplayNine0OrbitOK2Part17 b h

end UnionClosedBoundary.FiniteMask
