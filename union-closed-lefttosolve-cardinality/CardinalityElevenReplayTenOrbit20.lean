import CardinalityElevenReplayTenOrbit20Part0
import CardinalityElevenReplayTenOrbit20Part1
import CardinalityElevenReplayTenOrbit20Part2
import CardinalityElevenReplayTenOrbit20Part3
import CardinalityElevenReplayTenOrbit20Part4
import CardinalityElevenReplayTenOrbit20Part5
import CardinalityElevenReplayTenOrbit20Part6
import CardinalityElevenReplayTenOrbit20Part7
import CardinalityElevenReplayTenOrbit20Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK20 : ∀ b∈cardinalityElevenReplayTenWires20, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix20 57 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires20,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK20Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part5 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part6 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part7 b h
  · exact cardinalityElevenReplayTenOrbitOK20Part8 b h

end UnionClosedBoundary.FiniteMask
