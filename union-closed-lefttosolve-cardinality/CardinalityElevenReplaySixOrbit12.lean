import CardinalityElevenReplaySixOrbit12Part0
import CardinalityElevenReplaySixOrbit12Part1
import CardinalityElevenReplaySixOrbit12Part2
import CardinalityElevenReplaySixOrbit12Part3
import CardinalityElevenReplaySixOrbit12Part4
import CardinalityElevenReplaySixOrbit12Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK12 : ∀ b∈cardinalityElevenReplaySixWires12, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix12 841 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires12,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK12Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK12Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK12Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK12Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK12Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK12Part5 b h

end UnionClosedBoundary.FiniteMask
