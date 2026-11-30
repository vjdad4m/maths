import CardinalityElevenReplaySixOrbit11Part0
import CardinalityElevenReplaySixOrbit11Part1
import CardinalityElevenReplaySixOrbit11Part2
import CardinalityElevenReplaySixOrbit11Part3
import CardinalityElevenReplaySixOrbit11Part4
import CardinalityElevenReplaySixOrbit11Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK11 : ∀ b∈cardinalityElevenReplaySixWires11, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix11 331 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires11,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK11Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK11Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK11Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK11Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK11Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK11Part5 b h

end UnionClosedBoundary.FiniteMask
