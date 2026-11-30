import CardinalityElevenReplaySevenGuardOrbit12Part0
import CardinalityElevenReplaySevenGuardOrbit12Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK12 : ∀ b∈cardinalityElevenReplaySevenGuardWires12, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix12 25 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires12_0 ++ cardinalityElevenReplaySevenGuardWires12_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK12Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK12Part0 b h

end UnionClosedBoundary.FiniteMask
