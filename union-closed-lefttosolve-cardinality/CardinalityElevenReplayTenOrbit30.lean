import CardinalityElevenReplayTenOrbit30Part0
import CardinalityElevenReplayTenOrbit30Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK30 : ∀ b∈cardinalityElevenReplayTenWires30, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix30 1033 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires30,List.mem_append] at h
  rcases h with (h|h)
  · exact cardinalityElevenReplayTenOrbitOK30Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK30Part1 b h

end UnionClosedBoundary.FiniteMask
