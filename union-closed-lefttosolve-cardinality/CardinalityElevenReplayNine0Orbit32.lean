import CardinalityElevenReplayNine0Orbit32Part0
import CardinalityElevenReplayNine0Orbit32Part1
import CardinalityElevenReplayNine0Orbit32Part2
import CardinalityElevenReplayNine0Orbit32Part3
import CardinalityElevenReplayNine0Orbit32Part4
import CardinalityElevenReplayNine0Orbit32Part5
import CardinalityElevenReplayNine0Orbit32Part6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK32 : ∀ b∈cardinalityElevenReplayNine0Wires32, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix32 27 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires32,List.mem_append] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK32Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK32Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK32Part2 b h
  · exact cardinalityElevenReplayNine0OrbitOK32Part3 b h
  · exact cardinalityElevenReplayNine0OrbitOK32Part4 b h
  · exact cardinalityElevenReplayNine0OrbitOK32Part5 b h
  · exact cardinalityElevenReplayNine0OrbitOK32Part6 b h

end UnionClosedBoundary.FiniteMask
