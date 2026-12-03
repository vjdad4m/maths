import CardinalityTwelveNineTiedThreeCoreTripleOrbit1Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit1Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit1Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK1 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires1, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix1 56 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires1_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires1_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires1_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK1Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK1Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK1Part0 b h

end UnionClosedBoundary.FiniteMask
