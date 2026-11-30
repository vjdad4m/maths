import CardinalityElevenReplayTenOrbit2Part0
import CardinalityElevenReplayTenOrbit2Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK2 : ∀ b∈cardinalityElevenReplayTenWires2, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix2 1537 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires2,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayTenOrbitOK2Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK2Part1 b h

end UnionClosedBoundary.FiniteMask
