import CardinalityElevenReplayNine0Orbit26Part0
import CardinalityElevenReplayNine0Orbit26Part1
import CardinalityElevenReplayNine0Orbit26Part2
import CardinalityElevenReplayNine0Orbit26Part3
import CardinalityElevenReplayNine0Orbit26Part4
import CardinalityElevenReplayNine0Orbit26Part5
import CardinalityElevenReplayNine0Orbit26Part6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK26 : ∀ b∈cardinalityElevenReplayNine0Wires26, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix26 25 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires26,List.mem_append] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK26Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK26Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK26Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK26Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK26Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK26Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK26Part6 b h

end UnionClosedBoundary.FiniteMask
