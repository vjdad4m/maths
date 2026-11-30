import CardinalityElevenReplayTenOrbit12Part0
import CardinalityElevenReplayTenOrbit12Part1
import CardinalityElevenReplayTenOrbit12Part2
import CardinalityElevenReplayTenOrbit12Part3
import CardinalityElevenReplayTenOrbit12Part4
import CardinalityElevenReplayTenOrbit12Part5
import CardinalityElevenReplayTenOrbit12Part6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplayTenOrbitOK12 : ∀ b∈cardinalityElevenReplayTenWires12, orbitChoiceValid cardinalityElevenReplayTenShape cardinalityElevenReplayTenFix12 25 b := by
  intro b h
  simp only [cardinalityElevenReplayTenWires12,List.mem_append] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplayTenOrbitOK12Part0 b h
  · exact cardinalityElevenReplayTenOrbitOK12Part1 b h
  · exact cardinalityElevenReplayTenOrbitOK12Part2 b h
  · exact cardinalityElevenReplayTenOrbitOK12Part3 b h
  · exact cardinalityElevenReplayTenOrbitOK12Part4 b h
  · exact cardinalityElevenReplayTenOrbitOK12Part5 b h
  · exact cardinalityElevenReplayTenOrbitOK12Part6 b h

end UnionClosedBoundary.FiniteMask
