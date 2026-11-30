import CardinalityElevenReplaySixOrbit44Part0
import CardinalityElevenReplaySixOrbit44Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK44 : ∀ b∈cardinalityElevenReplaySixWires44, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix44 770 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires44,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK44Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK44Part1 b h

end UnionClosedBoundary.FiniteMask
