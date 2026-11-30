import CardinalityElevenReplaySixOrbit53Part0
import CardinalityElevenReplaySixOrbit53Part1
import CardinalityElevenReplaySixOrbit53Part2
import CardinalityElevenReplaySixOrbit53Part3
import CardinalityElevenReplaySixOrbit53Part4
import CardinalityElevenReplaySixOrbit53Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK53 : ∀ b∈cardinalityElevenReplaySixWires53, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix53 326 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires53,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK53Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK53Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK53Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK53Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK53Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK53Part5 b h

end UnionClosedBoundary.FiniteMask
