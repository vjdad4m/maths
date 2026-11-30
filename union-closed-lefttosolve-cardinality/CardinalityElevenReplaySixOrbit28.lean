import CardinalityElevenReplaySixOrbit28Part0
import CardinalityElevenReplaySixOrbit28Part1
import CardinalityElevenReplaySixOrbit28Part2
import CardinalityElevenReplaySixOrbit28Part3
import CardinalityElevenReplaySixOrbit28Part4
import CardinalityElevenReplaySixOrbit28Part5
import CardinalityElevenReplaySixOrbit28Part6
import CardinalityElevenReplaySixOrbit28Part7
import CardinalityElevenReplaySixOrbit28Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK28 : ∀ b∈cardinalityElevenReplaySixWires28, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix28 457 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires28,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK28Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part7 b h
  · exact cardinalityElevenReplaySixOrbitOK28Part8 b h

end UnionClosedBoundary.FiniteMask
