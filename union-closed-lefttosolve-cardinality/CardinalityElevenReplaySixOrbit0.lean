import CardinalityElevenReplaySixOrbit0Part0
import CardinalityElevenReplaySixOrbit0Part1
import CardinalityElevenReplaySixOrbit0Part2
import CardinalityElevenReplaySixOrbit0Part3
import CardinalityElevenReplaySixOrbit0Part4
import CardinalityElevenReplaySixOrbit0Part5
import CardinalityElevenReplaySixOrbit0Part6
import CardinalityElevenReplaySixOrbit0Part7

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK0 : ∀ b∈cardinalityElevenReplaySixWires0, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix0 67 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires0,List.mem_append] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK0Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK0Part7 b h

end UnionClosedBoundary.FiniteMask
