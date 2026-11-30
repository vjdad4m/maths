import CardinalityElevenReplaySixOrbit103Part0
import CardinalityElevenReplaySixOrbit103Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK103 : ∀ b∈cardinalityElevenReplaySixWires103, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix103 641 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires103,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK103Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK103Part1 b h

end UnionClosedBoundary.FiniteMask
