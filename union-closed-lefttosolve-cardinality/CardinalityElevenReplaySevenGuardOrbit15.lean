import CardinalityElevenReplaySevenGuardOrbit15Part0
import CardinalityElevenReplaySevenGuardOrbit15Part1
import CardinalityElevenReplaySevenGuardOrbit15Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK15 : ∀ b∈cardinalityElevenReplaySevenGuardWires15, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix15 642 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires15_0 ++ cardinalityElevenReplaySevenGuardWires15_1 ++ cardinalityElevenReplaySevenGuardWires15_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK15Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK15Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK15Part0 b h

end UnionClosedBoundary.FiniteMask
