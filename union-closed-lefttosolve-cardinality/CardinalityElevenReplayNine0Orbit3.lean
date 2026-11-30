import CardinalityElevenReplayNine0Orbit3Part0
import CardinalityElevenReplayNine0Orbit3Part1
import CardinalityElevenReplayNine0Orbit3Part2
import CardinalityElevenReplayNine0Orbit3Part3
import CardinalityElevenReplayNine0Orbit3Part4
import CardinalityElevenReplayNine0Orbit3Part5
import CardinalityElevenReplayNine0Orbit3Part6
import CardinalityElevenReplayNine0Orbit3Part7
import CardinalityElevenReplayNine0Orbit3Part8
import CardinalityElevenReplayNine0Orbit3Part9
import CardinalityElevenReplayNine0Orbit3Part10
import CardinalityElevenReplayNine0Orbit3Part11
import CardinalityElevenReplayNine0Orbit3Part12
import CardinalityElevenReplayNine0Orbit3Part13
import CardinalityElevenReplayNine0Orbit3Part14
import CardinalityElevenReplayNine0Orbit3Part15
import CardinalityElevenReplayNine0Orbit3Part16
import CardinalityElevenReplayNine0Orbit3Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK3 : ∀ b∈cardinalityElevenReplayNine0Wires3, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix3 31 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires3,List.mem_append] at h
  rcases h with (((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK3Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part8 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part9 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part10 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part11 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part12 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part13 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part14 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part15 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part16 b h
  · exact cardinalityElevenReplayNine0OrbitOK3Part17 b h

end UnionClosedBoundary.FiniteMask
