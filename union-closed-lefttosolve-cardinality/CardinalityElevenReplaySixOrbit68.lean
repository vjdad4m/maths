import CardinalityElevenReplaySixOrbit68Part0
import CardinalityElevenReplaySixOrbit68Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK68 : ∀ b∈cardinalityElevenReplaySixWires68, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix68 140 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires68,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK68Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK68Part1 b h

end UnionClosedBoundary.FiniteMask
