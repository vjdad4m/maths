import CardinalityElevenReplaySixOrbit2Part0
import CardinalityElevenReplaySixOrbit2Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK2 : ∀ b∈cardinalityElevenReplaySixWires2, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix2 448 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires2,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK2Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK2Part1 b h

end UnionClosedBoundary.FiniteMask
