import CardinalityElevenReplaySevenGuardOrbit31Part0
import CardinalityElevenReplaySevenGuardOrbit31Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySevenGuardOrbitOK31 : ∀ b∈cardinalityElevenReplaySevenGuardWires31, orbitChoiceValid cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardFix31 21 b := by
  intro b h
  change b ∈ (cardinalityElevenReplaySevenGuardWires31_0 ++ cardinalityElevenReplaySevenGuardWires31_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenReplaySevenGuardOrbitOK31Part1 b
  intro h
  exact cardinalityElevenReplaySevenGuardOrbitOK31Part0 b h

end UnionClosedBoundary.FiniteMask
