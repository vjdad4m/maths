import CardinalityElevenReplayTenOrbit13Part0
import CardinalityElevenReplayTenOrbit13Part1
import CardinalityElevenReplayTenOrbit13Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK13 : ∀ b∈cardinalityElevenReplayTenWires13, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix13 56 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires13,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK13Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK13Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK13Part2 b h

end UnionClosedBoundary.FiniteMask
