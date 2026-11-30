import CardinalityElevenReplaySixOrbit66Part0
import CardinalityElevenReplaySixOrbit66Part1
import CardinalityElevenReplaySixOrbit66Part2
import CardinalityElevenReplaySixOrbit66Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK66 : ∀ b∈cardinalityElevenReplaySixWires66, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix66 133 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires66,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK66Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK66Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK66Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK66Part3 b h

end UnionClosedBoundary.FiniteMask
