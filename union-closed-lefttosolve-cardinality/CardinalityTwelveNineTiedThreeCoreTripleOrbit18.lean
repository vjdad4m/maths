import CardinalityTwelveNineTiedThreeCoreTripleOrbit18Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit18Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit18Part2
import CardinalityTwelveNineTiedThreeCoreTripleOrbit18Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK18 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires18, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix18 201 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires18_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires18_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires18_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires18_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK18Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK18Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK18Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK18Part0 b h

end UnionClosedBoundary.FiniteMask
