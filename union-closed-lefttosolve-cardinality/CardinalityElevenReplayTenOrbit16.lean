import CardinalityElevenReplayTenOrbit16Part0
import CardinalityElevenReplayTenOrbit16Part1
import CardinalityElevenReplayTenOrbit16Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK16 : ∀ b∈cardinalityElevenReplayTenWires16, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix16 1048 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires16,List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK16Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK16Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK16Part2 b h

end UnionClosedBoundary.FiniteMask
