import CardinalityElevenReplayNine0Orbit15Part0
import CardinalityElevenReplayNine0Orbit15Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK15 : ∀ b∈cardinalityElevenReplayNine0Wires15, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix15 177 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires15,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK15Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK15Part1 b h

end UnionClosedBoundary.FiniteMask
