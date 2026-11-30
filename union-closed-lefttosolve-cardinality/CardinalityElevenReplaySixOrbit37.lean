import CardinalityElevenReplaySixOrbit37Part0
import CardinalityElevenReplaySixOrbit37Part1
import CardinalityElevenReplaySixOrbit37Part2
import CardinalityElevenReplaySixOrbit37Part3
import CardinalityElevenReplaySixOrbit37Part4
import CardinalityElevenReplaySixOrbit37Part5
import CardinalityElevenReplaySixOrbit37Part6
import CardinalityElevenReplaySixOrbit37Part7
import CardinalityElevenReplaySixOrbit37Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK37 : ∀ b∈cardinalityElevenReplaySixWires37, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix37 579 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires37,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK37Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part7 b h
  · exact cardinalityElevenReplaySixOrbitOK37Part8 b h

end UnionClosedBoundary.FiniteMask
