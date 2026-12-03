import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part2
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part3
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part4
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part5
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part6
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part7
import CardinalityTwelveNineTiedThreeCoreTripleOrbit4Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires4, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix4 57 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires4_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_3 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_4 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_5 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_6 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_7 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_8) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
