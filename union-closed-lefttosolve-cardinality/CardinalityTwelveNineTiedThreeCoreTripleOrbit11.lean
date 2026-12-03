import CardinalityTwelveNineTiedThreeCoreTripleOrbit11Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit11Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK11 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires11, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix11 67 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires11_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires11_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK11Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK11Part0 b h

end UnionClosedBoundary.FiniteMask
