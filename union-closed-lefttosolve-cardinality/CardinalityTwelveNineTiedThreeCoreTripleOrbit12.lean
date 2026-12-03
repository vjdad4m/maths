import CardinalityTwelveNineTiedThreeCoreTripleOrbit12Part0
import CardinalityTwelveNineTiedThreeCoreTripleOrbit12Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveNineTiedThreeCoreTripleOrbitOK12 : ∀ b∈cardinalityTwelveNineTiedThreeCoreTripleWires12, orbitChoiceValid cardinalityTwelveNineTiedThreeCoreTripleShape cardinalityTwelveNineTiedThreeCoreTripleFix12 11 b := by
  intro b h
  change b ∈ (cardinalityTwelveNineTiedThreeCoreTripleWires12_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires12_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK12Part1 b
  intro h
  exact cardinalityTwelveNineTiedThreeCoreTripleOrbitOK12Part0 b h

end UnionClosedBoundary.FiniteMask
