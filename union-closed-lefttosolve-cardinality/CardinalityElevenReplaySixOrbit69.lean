import CardinalityElevenReplaySixOrbit69Part0
import CardinalityElevenReplaySixOrbit69Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK69 : ∀ b∈cardinalityElevenReplaySixWires69, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix69 385 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires69,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK69Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK69Part1 b h

end UnionClosedBoundary.FiniteMask
