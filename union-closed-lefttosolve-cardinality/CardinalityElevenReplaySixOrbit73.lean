import CardinalityElevenReplaySixOrbit73Part0
import CardinalityElevenReplaySixOrbit73Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK73 : ∀ b∈cardinalityElevenReplaySixWires73, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix73 196 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires73,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK73Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK73Part1 b h

end UnionClosedBoundary.FiniteMask
