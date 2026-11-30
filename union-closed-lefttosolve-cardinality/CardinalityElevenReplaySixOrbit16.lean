import CardinalityElevenReplaySixOrbit16Part0
import CardinalityElevenReplaySixOrbit16Part1
import CardinalityElevenReplaySixOrbit16Part2
import CardinalityElevenReplaySixOrbit16Part3
import CardinalityElevenReplaySixOrbit16Part4
import CardinalityElevenReplaySixOrbit16Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK16 : ∀ b∈cardinalityElevenReplaySixWires16, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix16 325 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires16,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK16Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK16Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK16Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK16Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK16Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK16Part5 b h

end UnionClosedBoundary.FiniteMask
