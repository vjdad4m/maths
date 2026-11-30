import CardinalityElevenReplayNine0Orbit8Part0
import CardinalityElevenReplayNine0Orbit8Part1
import CardinalityElevenReplayNine0Orbit8Part2
import CardinalityElevenReplayNine0Orbit8Part3
import CardinalityElevenReplayNine0Orbit8Part4
import CardinalityElevenReplayNine0Orbit8Part5
import CardinalityElevenReplayNine0Orbit8Part6
import CardinalityElevenReplayNine0Orbit8Part7
import CardinalityElevenReplayNine0Orbit8Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK8 : ∀ b∈cardinalityElevenReplayNine0Wires8, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix8 51 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires8,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK8Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part6 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part7 b h
  · exact cardinalityElevenReplayNine0OrbitOK8Part8 b h

end UnionClosedBoundary.FiniteMask
