import CardinalityElevenReplayTenOrbit3Part0
import CardinalityElevenReplayTenOrbit3Part1
import CardinalityElevenReplayTenOrbit3Part2
import CardinalityElevenReplayTenOrbit3Part3
import CardinalityElevenReplayTenOrbit3Part4
import CardinalityElevenReplayTenOrbit3Part5
import CardinalityElevenReplayTenOrbit3Part6
import CardinalityElevenReplayTenOrbit3Part7
import CardinalityElevenReplayTenOrbit3Part8
import CardinalityElevenReplayTenOrbit3Part9
import CardinalityElevenReplayTenOrbit3Part10
import CardinalityElevenReplayTenOrbit3Part11
import CardinalityElevenReplayTenOrbit3Part12
import CardinalityElevenReplayTenOrbit3Part13
import CardinalityElevenReplayTenOrbit3Part14
import CardinalityElevenReplayTenOrbit3Part15
import CardinalityElevenReplayTenOrbit3Part16
import CardinalityElevenReplayTenOrbit3Part17

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK3 : ∀ b∈cardinalityElevenReplayTenWires3, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix3 15 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires3,List.mem_append] at h
  rcases h with (((((((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK3Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part5 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part6 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part7 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part8 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part9 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part10 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part11 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part12 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part13 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part14 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part15 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part16 b h
  · exact cardinalityElevenReplayTenOrbitOK3Part17 b h

end UnionClosedBoundary.FiniteMask
