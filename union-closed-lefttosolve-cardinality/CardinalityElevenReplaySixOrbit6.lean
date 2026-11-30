import CardinalityElevenReplaySixOrbit6Part0
import CardinalityElevenReplaySixOrbit6Part1
import CardinalityElevenReplaySixOrbit6Part2
import CardinalityElevenReplaySixOrbit6Part3
import CardinalityElevenReplaySixOrbit6Part4
import CardinalityElevenReplaySixOrbit6Part5
import CardinalityElevenReplaySixOrbit6Part6
import CardinalityElevenReplaySixOrbit6Part7
import CardinalityElevenReplaySixOrbit6Part8
import CardinalityElevenReplaySixOrbit6Part9
import CardinalityElevenReplaySixOrbit6Part10
import CardinalityElevenReplaySixOrbit6Part11
import CardinalityElevenReplaySixOrbit6Part12
import CardinalityElevenReplaySixOrbit6Part13
import CardinalityElevenReplaySixOrbit6Part14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK6 : ∀ b∈cardinalityElevenReplaySixWires6, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix6 451 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires6,List.mem_append] at h
  rcases h with ((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK6Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part7 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part8 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part9 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part10 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part11 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part12 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part13 b h
  · exact cardinalityElevenReplaySixOrbitOK6Part14 b h

end UnionClosedBoundary.FiniteMask
