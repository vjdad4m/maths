import CardinalityTwelveSevenTiedPairTripleOrbit0Part0
import CardinalityTwelveSevenTiedPairTripleOrbit0Part1
import CardinalityTwelveSevenTiedPairTripleOrbit0Part2
import CardinalityTwelveSevenTiedPairTripleOrbit0Part3
import CardinalityTwelveSevenTiedPairTripleOrbit0Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK0 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires0, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix0 7 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires0_0 ++ cardinalityTwelveSevenTiedPairTripleWires0_1 ++ cardinalityTwelveSevenTiedPairTripleWires0_2 ++ cardinalityTwelveSevenTiedPairTripleWires0_3 ++ cardinalityTwelveSevenTiedPairTripleWires0_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK0Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK0Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK0Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK0Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK0Part0 b h

end UnionClosedBoundary.FiniteMask
