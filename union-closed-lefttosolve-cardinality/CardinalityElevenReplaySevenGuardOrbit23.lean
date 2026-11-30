import CardinalityElevenReplaySevenGuardOrbit23Part0
import CardinalityElevenReplaySevenGuardOrbit23Part1
import CardinalityElevenReplaySevenGuardOrbit23Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK23 : ∀ b∈cardinalityElevenReplaySevenGuardWires23, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix23 268 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires23_0 ++ cardinalityElevenReplaySevenGuardWires23_1 ++ cardinalityElevenReplaySevenGuardWires23_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK23Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK23Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK23Part0 b h

end UnionClosedBoundary.FiniteMask
