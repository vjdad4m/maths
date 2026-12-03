import CardinalityTwelveSevenTiedPairTripleOrbit4Part0
import CardinalityTwelveSevenTiedPairTripleOrbit4Part1
import CardinalityTwelveSevenTiedPairTripleOrbit4Part2
import CardinalityTwelveSevenTiedPairTripleOrbit4Part3
import CardinalityTwelveSevenTiedPairTripleOrbit4Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK4 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires4, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix4 391 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires4_0 ++ cardinalityTwelveSevenTiedPairTripleWires4_1 ++ cardinalityTwelveSevenTiedPairTripleWires4_2 ++ cardinalityTwelveSevenTiedPairTripleWires4_3 ++ cardinalityTwelveSevenTiedPairTripleWires4_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK4Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK4Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK4Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK4Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK4Part0 b h

end UnionClosedBoundary.FiniteMask
