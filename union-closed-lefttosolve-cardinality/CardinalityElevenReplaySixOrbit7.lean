import CardinalityElevenReplaySixOrbit7Part0
import CardinalityElevenReplaySixOrbit7Part1
import CardinalityElevenReplaySixOrbit7Part2
import CardinalityElevenReplaySixOrbit7Part3
import CardinalityElevenReplaySixOrbit7Part4
import CardinalityElevenReplaySixOrbit7Part5
import CardinalityElevenReplaySixOrbit7Part6
import CardinalityElevenReplaySixOrbit7Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK7 : ∀ b∈cardinalityElevenReplaySixWires7, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix7 71 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires7,List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK7Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK7Part7 b h

end UnionClosedBoundary.FiniteMask
