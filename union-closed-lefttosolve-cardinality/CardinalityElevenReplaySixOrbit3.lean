import CardinalityElevenReplaySixOrbit3Part0
import CardinalityElevenReplaySixOrbit3Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK3 : ∀ b∈cardinalityElevenReplaySixWires3, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix3 7 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires3,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK3Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK3Part1 b h

end UnionClosedBoundary.FiniteMask
