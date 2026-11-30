import CardinalityElevenReplaySixOrbit67Part0
import CardinalityElevenReplaySixOrbit67Part1
import CardinalityElevenReplaySixOrbit67Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK67 : ∀ b∈cardinalityElevenReplaySixWires67, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix67 388 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires67,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK67Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK67Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK67Part2 b h

end UnionClosedBoundary.FiniteMask
