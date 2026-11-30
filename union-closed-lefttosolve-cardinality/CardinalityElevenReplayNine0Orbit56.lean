import CardinalityElevenReplayNine0Orbit56Part0
import CardinalityElevenReplayNine0Orbit56Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK56 : ∀ b∈cardinalityElevenReplayNine0Wires56, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix56 98 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires56,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayNine0OrbitOK56Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK56Part1 b h

end UnionClosedBoundary.FiniteMask
