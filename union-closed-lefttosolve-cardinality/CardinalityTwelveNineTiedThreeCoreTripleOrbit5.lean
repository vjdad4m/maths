import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part2
import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part3
import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part4
import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part5
import CardinalityTwelveNineTiedThreeCoreTripleOrbit5Part6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires5, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix5 27 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires5_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_3 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_4 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_5 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_6) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK5Part0 b h

end UnionClosedBoundary.FiniteMask
