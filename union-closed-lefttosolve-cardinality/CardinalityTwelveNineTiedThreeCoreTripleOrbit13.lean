import CardinalityTwelveNineTiedThreeCoreTripleOrbit13Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit13Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK13 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires13, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix13 88 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires13_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires13_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK13Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK13Part0 b h

end UnionClosedBoundary.FiniteMask
