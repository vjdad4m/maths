import CardinalityTwelveNineTiedThreeCoreTripleOrbit29Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit29Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK29 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires29, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix29 104 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires29_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires29_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK29Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK29Part0 b h

end UnionClosedBoundary.FiniteMask
