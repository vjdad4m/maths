import CardinalityElevenReplaySevenGuardOrbit22Part0
import CardinalityElevenReplaySevenGuardOrbit22Part1
import CardinalityElevenReplaySevenGuardOrbit22Part2
import CardinalityElevenReplaySevenGuardOrbit22Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK22 : ∀ b∈cardinalityElevenReplaySevenGuardWires22, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix22 261 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires22_0 ++ cardinalityElevenReplaySevenGuardWires22_1 ++ cardinalityElevenReplaySevenGuardWires22_2 ++ cardinalityElevenReplaySevenGuardWires22_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK22Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK22Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK22Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK22Part0 b h

end UnionClosedBoundary.FiniteMask
