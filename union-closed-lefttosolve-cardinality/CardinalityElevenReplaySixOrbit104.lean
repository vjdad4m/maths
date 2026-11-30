import CardinalityElevenReplaySixOrbit104Part0
import CardinalityElevenReplaySixOrbit104Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK104 : ∀ b∈cardinalityElevenReplaySixWires104, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix104 648 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires104,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplaySixOrbitOK104Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK104Part1 b h

end UnionClosedBoundary.FiniteMask
