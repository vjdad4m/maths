import CardinalityTwelveSevenTiedPairTripleOrbit22Part0
import CardinalityTwelveSevenTiedPairTripleOrbit22Part1
import CardinalityTwelveSevenTiedPairTripleOrbit22Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK22 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires22, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix22 27 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires22_0 ++ cardinalityTwelveSevenTiedPairTripleWires22_1 ++ cardinalityTwelveSevenTiedPairTripleWires22_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK22Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK22Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK22Part0 b h

end UnionClosedBoundary.FiniteMask
