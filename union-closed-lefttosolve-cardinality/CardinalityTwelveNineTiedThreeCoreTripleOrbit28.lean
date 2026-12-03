import CardinalityTwelveNineTiedThreeCoreTripleOrbit28Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit28Part1
import CardinalityTwelveNineTiedThreeCoreTripleOrbit28Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK28 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires28, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix28 42 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires28_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires28_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires28_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK28Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK28Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK28Part0 b h

end UnionClosedBoundary.FiniteMask
