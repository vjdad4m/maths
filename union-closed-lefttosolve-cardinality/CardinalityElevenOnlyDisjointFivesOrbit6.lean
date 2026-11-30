import CardinalityElevenOnlyDisjointFivesOrbit6Part0
import CardinalityElevenOnlyDisjointFivesOrbit6Part1
import CardinalityElevenOnlyDisjointFivesOrbit6Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenOnlyDisjointFivesOrbitOK6 : ∀ b∈cardinalityElevenOnlyDisjointFivesWires6, orbitChoiceValid cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesFix6 296 b := by
  intro b h
  change b ∈ (cardinalityElevenOnlyDisjointFivesWires6_0 ++ cardinalityElevenOnlyDisjointFivesWires6_1 ++ cardinalityElevenOnlyDisjointFivesWires6_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOnlyDisjointFivesOrbitOK6Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityElevenOnlyDisjointFivesOrbitOK6Part1 b
  intro h
  exact cardinalityElevenOnlyDisjointFivesOrbitOK6Part0 b h

end UnionClosedBoundary.FiniteMask
