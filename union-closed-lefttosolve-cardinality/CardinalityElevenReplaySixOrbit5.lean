import CardinalityElevenReplaySixOrbit5Part0
import CardinalityElevenReplaySixOrbit5Part1
import CardinalityElevenReplaySixOrbit5Part2
import CardinalityElevenReplaySixOrbit5Part3
import CardinalityElevenReplaySixOrbit5Part4
import CardinalityElevenReplaySixOrbit5Part5
import CardinalityElevenReplaySixOrbit5Part6
import CardinalityElevenReplaySixOrbit5Part7
import CardinalityElevenReplaySixOrbit5Part8
import CardinalityElevenReplaySixOrbit5Part9
import CardinalityElevenReplaySixOrbit5Part10
import CardinalityElevenReplaySixOrbit5Part11
import CardinalityElevenReplaySixOrbit5Part12
import CardinalityElevenReplaySixOrbit5Part13
import CardinalityElevenReplaySixOrbit5Part14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK5 : ∀ b∈cardinalityElevenReplaySixWires5, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix5 199 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires5,List.mem_append] at h
  rcases h with ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK5Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part7 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part8 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part9 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part10 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part11 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part12 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part13 b h
  · exact cardinalityElevenReplaySixOrbitOK5Part14 b h

end UnionClosedBoundary.FiniteMask
