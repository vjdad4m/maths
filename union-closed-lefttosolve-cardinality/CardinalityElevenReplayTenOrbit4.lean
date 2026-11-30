import CardinalityElevenReplayTenOrbit4Part0
import CardinalityElevenReplayTenOrbit4Part1
import CardinalityElevenReplayTenOrbit4Part2
import CardinalityElevenReplayTenOrbit4Part3
import CardinalityElevenReplayTenOrbit4Part4
import CardinalityElevenReplayTenOrbit4Part5
import CardinalityElevenReplayTenOrbit4Part6
import CardinalityElevenReplayTenOrbit4Part7
import CardinalityElevenReplayTenOrbit4Part8
import CardinalityElevenReplayTenOrbit4Part9
import CardinalityElevenReplayTenOrbit4Part10
import CardinalityElevenReplayTenOrbit4Part11
import CardinalityElevenReplayTenOrbit4Part12
import CardinalityElevenReplayTenOrbit4Part13
import CardinalityElevenReplayTenOrbit4Part14
import CardinalityElevenReplayTenOrbit4Part15
import CardinalityElevenReplayTenOrbit4Part16
import CardinalityElevenReplayTenOrbit4Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK4 : ∀ b∈cardinalityElevenReplayTenWires4, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix4 31 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires4,List.mem_append] at h
  rcases h with (((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK4Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part5 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part6 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part7 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part8 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part9 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part10 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part11 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part12 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part13 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part14 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part15 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part16 b h
  · exact cardinalityElevenReplayTenOrbitOK4Part17 b h

end UnionClosedBoundary.FiniteMask
