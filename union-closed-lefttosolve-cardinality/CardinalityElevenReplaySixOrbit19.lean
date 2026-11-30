import CardinalityElevenReplaySixOrbit19Part0
import CardinalityElevenReplaySixOrbit19Part1
import CardinalityElevenReplaySixOrbit19Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK19 : ∀ b∈cardinalityElevenReplaySixWires19, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix19 269 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires19,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK19Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK19Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK19Part2 b h

end UnionClosedBoundary.FiniteMask
