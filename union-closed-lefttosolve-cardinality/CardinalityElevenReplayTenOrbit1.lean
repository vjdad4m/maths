import CardinalityElevenReplayTenOrbit1Part0
import CardinalityElevenReplayTenOrbit1Part1
import CardinalityElevenReplayTenOrbit1Part2
import CardinalityElevenReplayTenOrbit1Part3
import CardinalityElevenReplayTenOrbit1Part4
import CardinalityElevenReplayTenOrbit1Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK1 : ∀ b∈cardinalityElevenReplayTenWires1, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix1 1027 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires1,List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK1Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK1Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK1Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK1Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK1Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK1Part5 b h

end UnionClosedBoundary.FiniteMask
