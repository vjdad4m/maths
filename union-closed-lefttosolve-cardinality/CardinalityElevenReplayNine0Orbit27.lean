import CardinalityElevenReplayNine0Orbit27Part0
import CardinalityElevenReplayNine0Orbit27Part1
import CardinalityElevenReplayNine0Orbit27Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayNine0OrbitOK27 : ∀ b∈cardinalityElevenReplayNine0Wires27, orbitChoiceValid cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Fix27 56 b := by
  intro b h
  simp only [cardinalityElevenReplayNine0Wires27,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayNine0OrbitOK27Part0 b h
  · exact cardinalityElevenReplayNine0OrbitOK27Part1 b h
  · exact cardinalityElevenReplayNine0OrbitOK27Part2 b h

end UnionClosedBoundary.FiniteMask
