import CardinalityTwelveNineTiedThreeCoreTripleOrbit17Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit17Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit17Part2
import CardinalityTwelveNineTiedThreeCoreTripleOrbit17Part3

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK17 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires17, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix17 75 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires17_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires17_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires17_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires17_3) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK17Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK17Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK17Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK17Part0 b h

end UnionClosedBoundary.FiniteMask
