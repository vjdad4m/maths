import CardinalityElevenReplayTenOrbit0Part0
import CardinalityElevenReplayTenOrbit0Part1
import CardinalityElevenReplayTenOrbit0Part2
import CardinalityElevenReplayTenOrbit0Part3
import CardinalityElevenReplayTenOrbit0Part4
import CardinalityElevenReplayTenOrbit0Part5
import CardinalityElevenReplayTenOrbit0Part6
import CardinalityElevenReplayTenOrbit0Part7
import CardinalityElevenReplayTenOrbit0Part8
import CardinalityElevenReplayTenOrbit0Part9
import CardinalityElevenReplayTenOrbit0Part10
import CardinalityElevenReplayTenOrbit0Part11

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK0 : ∀ b∈cardinalityElevenReplayTenWires0, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix0 7 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires0,List.mem_append] at h
  rcases h with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK0Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part5 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part6 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part7 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part8 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part9 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part10 b h
  · exact cardinalityElevenReplayTenOrbitOK0Part11 b h

end UnionClosedBoundary.FiniteMask
