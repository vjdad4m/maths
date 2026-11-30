import CardinalityElevenReplaySixOrbit1Part0
import CardinalityElevenReplaySixOrbit1Part1
import CardinalityElevenReplaySixOrbit1Part2
import CardinalityElevenReplaySixOrbit1Part3
import CardinalityElevenReplaySixOrbit1Part4
import CardinalityElevenReplaySixOrbit1Part5
import CardinalityElevenReplaySixOrbit1Part6
import CardinalityElevenReplaySixOrbit1Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK1 : ∀ b∈cardinalityElevenReplaySixWires1, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix1 193 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires1,List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK1Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK1Part7 b h

end UnionClosedBoundary.FiniteMask
