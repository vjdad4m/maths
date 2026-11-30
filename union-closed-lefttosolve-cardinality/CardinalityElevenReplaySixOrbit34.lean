import CardinalityElevenReplaySixOrbit34Part0
import CardinalityElevenReplaySixOrbit34Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK34 : ∀ b∈cardinalityElevenReplaySixWires34, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix34 7 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires34,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK34Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK34Part1 b h

end UnionClosedBoundary.FiniteMask
