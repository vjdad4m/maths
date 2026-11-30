import CardinalityElevenReplayTenOrbit14Part0
import CardinalityElevenReplayTenOrbit14Part1
import CardinalityElevenReplayTenOrbit14Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK14 : ∀ b∈cardinalityElevenReplayTenWires14, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix14 1033 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires14,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK14Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK14Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK14Part2 b h

end UnionClosedBoundary.FiniteMask
