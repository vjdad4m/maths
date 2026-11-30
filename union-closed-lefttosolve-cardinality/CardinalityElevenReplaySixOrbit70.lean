import CardinalityElevenReplaySixOrbit70Part0
import CardinalityElevenReplaySixOrbit70Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK70 : ∀ b∈cardinalityElevenReplaySixWires70, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix70 193 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires70,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK70Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK70Part1 b h

end UnionClosedBoundary.FiniteMask
