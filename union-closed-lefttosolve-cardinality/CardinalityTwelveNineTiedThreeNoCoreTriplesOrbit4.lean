import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part0
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part1
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part2
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part3
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part4
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part5
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part6
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part7
import CardinalityTwelveNineTiedThreeNoCoreTriplesOrbit4Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4 : ∀ b∈cardinalityTwelveNineTiedThreeNoCoreTriplesWires4, orbitChoiceValid cardinalityTwelveNineTiedThreeNoCoreTriplesShape cardinalityTwelveNineTiedThreeNoCoreTriplesFix4 103 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_8) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part8 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part7 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part6 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part5 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeNoCoreTriplesOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
