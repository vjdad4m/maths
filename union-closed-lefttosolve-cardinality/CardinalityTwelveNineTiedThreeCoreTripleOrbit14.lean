import CardinalityTwelveNineTiedThreeCoreTripleOrbit14Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit14Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK14 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires14, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix14 200 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires14_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires14_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK14Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK14Part0 b h

end UnionClosedBoundary.FiniteMask
