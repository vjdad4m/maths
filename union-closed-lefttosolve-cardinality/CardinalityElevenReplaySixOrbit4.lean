import CardinalityElevenReplaySixOrbit4Part0
import CardinalityElevenReplaySixOrbit4Part1
import CardinalityElevenReplaySixOrbit4Part2
import CardinalityElevenReplaySixOrbit4Part3
import CardinalityElevenReplaySixOrbit4Part4
import CardinalityElevenReplaySixOrbit4Part5
import CardinalityElevenReplaySixOrbit4Part6
import CardinalityElevenReplaySixOrbit4Part7
import CardinalityElevenReplaySixOrbit4Part8
import CardinalityElevenReplaySixOrbit4Part9
import CardinalityElevenReplaySixOrbit4Part10
import CardinalityElevenReplaySixOrbit4Part11
import CardinalityElevenReplaySixOrbit4Part12
import CardinalityElevenReplaySixOrbit4Part13
import CardinalityElevenReplaySixOrbit4Part14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK4 : ∀ b∈cardinalityElevenReplaySixWires4, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix4 195 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires4,List.mem_append] at h
  rcases h with ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK4Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part7 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part8 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part9 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part10 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part11 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part12 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part13 b h
  · exact cardinalityElevenReplaySixOrbitOK4Part14 b h

end UnionClosedBoundary.FiniteMask
