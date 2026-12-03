import CardinalityTwelveSevenTiedPairTripleOrbit5Part0
import CardinalityTwelveSevenTiedPairTripleOrbit5Part1
import CardinalityTwelveSevenTiedPairTripleOrbit5Part2
import CardinalityTwelveSevenTiedPairTripleOrbit5Part3
import CardinalityTwelveSevenTiedPairTripleOrbit5Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK5 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires5, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix5 399 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires5_0 ++ cardinalityTwelveSevenTiedPairTripleWires5_1 ++ cardinalityTwelveSevenTiedPairTripleWires5_2 ++ cardinalityTwelveSevenTiedPairTripleWires5_3 ++ cardinalityTwelveSevenTiedPairTripleWires5_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK5Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK5Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK5Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK5Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK5Part0 b h

end UnionClosedBoundary.FiniteMask
