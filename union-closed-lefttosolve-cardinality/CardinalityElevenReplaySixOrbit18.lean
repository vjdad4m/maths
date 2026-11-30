import CardinalityElevenReplaySixOrbit18Part0
import CardinalityElevenReplaySixOrbit18Part1
import CardinalityElevenReplaySixOrbit18Part2
import CardinalityElevenReplaySixOrbit18Part3
import CardinalityElevenReplaySixOrbit18Part4
import CardinalityElevenReplaySixOrbit18Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK18 : ∀ b∈cardinalityElevenReplaySixWires18, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix18 837 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires18,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK18Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK18Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK18Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK18Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK18Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK18Part5 b h

end UnionClosedBoundary.FiniteMask
