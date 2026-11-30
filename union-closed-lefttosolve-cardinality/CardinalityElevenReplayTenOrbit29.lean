import CardinalityElevenReplayTenOrbit29Part0
import CardinalityElevenReplayTenOrbit29Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK29 : ∀ b∈cardinalityElevenReplayTenWires29, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix29 200 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires29,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayTenOrbitOK29Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK29Part1 b h

end UnionClosedBoundary.FiniteMask
