import CardinalityElevenReplaySixOrbit17Part0
import CardinalityElevenReplaySixOrbit17Part1
import CardinalityElevenReplaySixOrbit17Part2
import CardinalityElevenReplaySixOrbit17Part3
import CardinalityElevenReplaySixOrbit17Part4
import CardinalityElevenReplaySixOrbit17Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK17 : ∀ b∈cardinalityElevenReplaySixWires17, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix17 333 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires17,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK17Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK17Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK17Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK17Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK17Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK17Part5 b h

end UnionClosedBoundary.FiniteMask
