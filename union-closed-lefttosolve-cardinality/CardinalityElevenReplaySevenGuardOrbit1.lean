import CardinalityElevenReplaySevenGuardOrbit1Part0
import CardinalityElevenReplaySevenGuardOrbit1Part1
import CardinalityElevenReplaySevenGuardOrbit1Part2
import CardinalityElevenReplaySevenGuardOrbit1Part3
import CardinalityElevenReplaySevenGuardOrbit1Part4
import CardinalityElevenReplaySevenGuardOrbit1Part5

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK1 : ∀ b∈cardinalityElevenReplaySevenGuardWires1, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix1 385 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires1_0 ++ cardinalityElevenReplaySevenGuardWires1_1 ++ cardinalityElevenReplaySevenGuardWires1_2 ++ cardinalityElevenReplaySevenGuardWires1_3 ++ cardinalityElevenReplaySevenGuardWires1_4 ++ cardinalityElevenReplaySevenGuardWires1_5) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK1Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK1Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK1Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK1Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
