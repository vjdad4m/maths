import CardinalityTwelveNineTiedThreeCoreTripleOrbit2Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit2Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit2Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK2 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires2, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix2 11 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires2_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires2_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires2_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK2Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK2Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK2Part0 b h

end UnionClosedBoundary.FiniteMask
