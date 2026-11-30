import CardinalityElevenReplayTenOrbit15Part0
import CardinalityElevenReplayTenOrbit15Part1
import CardinalityElevenReplayTenOrbit15Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK15 : ∀ b∈cardinalityElevenReplayTenWires15, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix15 11 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires15,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK15Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK15Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK15Part2 b h

end UnionClosedBoundary.FiniteMask
