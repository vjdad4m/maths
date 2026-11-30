import CardinalityElevenReplaySevenGuardOrbit16Part0
import CardinalityElevenReplaySevenGuardOrbit16Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK16 : ∀ b∈cardinalityElevenReplaySevenGuardWires16, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix16 7 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires16_0 ++ cardinalityElevenReplaySevenGuardWires16_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK16Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK16Part0 b h

end UnionClosedBoundary.FiniteMask
