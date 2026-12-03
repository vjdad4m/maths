import CardinalityTwelveSevenTiedPairTripleOrbit17Part0
import CardinalityTwelveSevenTiedPairTripleOrbit17Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK17 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires17, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix17 11 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires17_0 ++ cardinalityTwelveSevenTiedPairTripleWires17_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK17Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK17Part0 b h

end UnionClosedBoundary.FiniteMask
