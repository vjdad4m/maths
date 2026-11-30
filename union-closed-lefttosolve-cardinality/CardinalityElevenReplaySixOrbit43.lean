import CardinalityElevenReplaySixOrbit43Part0
import CardinalityElevenReplaySixOrbit43Part1
import CardinalityElevenReplaySixOrbit43Part2
import CardinalityElevenReplaySixOrbit43Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK43 : ∀ b∈cardinalityElevenReplaySixWires43, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix43 322 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires43,List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK43Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK43Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK43Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK43Part3 b h

end UnionClosedBoundary.FiniteMask
