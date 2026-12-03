import CardinalityTwelveNineTiedThreeCoreTripleOrbit30Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit30Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK30 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires30, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix30 98 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires30_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires30_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK30Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK30Part0 b h

end UnionClosedBoundary.FiniteMask
