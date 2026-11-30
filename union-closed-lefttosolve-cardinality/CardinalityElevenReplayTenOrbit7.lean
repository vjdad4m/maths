import CardinalityElevenReplayTenOrbit7Part0
import CardinalityElevenReplayTenOrbit7Part1
import CardinalityElevenReplayTenOrbit7Part2
import CardinalityElevenReplayTenOrbit7Part3
import CardinalityElevenReplayTenOrbit7Part4
import CardinalityElevenReplayTenOrbit7Part5
import CardinalityElevenReplayTenOrbit7Part6
import CardinalityElevenReplayTenOrbit7Part7
import CardinalityElevenReplayTenOrbit7Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK7 : ∀ b∈cardinalityElevenReplayTenWires7, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix7 51 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires7,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK7Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part5 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part6 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part7 b h
  · exact cardinalityElevenReplayTenOrbitOK7Part8 b h

end UnionClosedBoundary.FiniteMask
