import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part2
import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part3
import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part4
import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part5
import CardinalityTwelveNineTiedThreeCoreTripleOrbit0Part6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires0, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix0 25 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires0_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_3 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_4 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_5 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_6) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
