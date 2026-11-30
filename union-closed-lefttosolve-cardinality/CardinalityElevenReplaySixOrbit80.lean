import CardinalityElevenReplaySixOrbit80Part0
import CardinalityElevenReplaySixOrbit80Part1
import CardinalityElevenReplaySixOrbit80Part2
import CardinalityElevenReplaySixOrbit80Part3
import CardinalityElevenReplaySixOrbit80Part4
import CardinalityElevenReplaySixOrbit80Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK80 : ∀ b∈cardinalityElevenReplaySixWires80, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix80 389 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires80,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK80Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK80Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK80Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK80Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK80Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK80Part5 b h

end UnionClosedBoundary.FiniteMask
