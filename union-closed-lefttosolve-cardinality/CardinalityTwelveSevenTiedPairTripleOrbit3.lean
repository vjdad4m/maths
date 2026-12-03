import CardinalityTwelveSevenTiedPairTripleOrbit3Part0
import CardinalityTwelveSevenTiedPairTripleOrbit3Part1
import CardinalityTwelveSevenTiedPairTripleOrbit3Part2
import CardinalityTwelveSevenTiedPairTripleOrbit3Part3
import CardinalityTwelveSevenTiedPairTripleOrbit3Part4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK3 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires3, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix3 15 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires3_0 ++ cardinalityTwelveSevenTiedPairTripleWires3_1 ++ cardinalityTwelveSevenTiedPairTripleWires3_2 ++ cardinalityTwelveSevenTiedPairTripleWires3_3 ++ cardinalityTwelveSevenTiedPairTripleWires3_4) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK3Part4 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK3Part3 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK3Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK3Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK3Part0 b h

end UnionClosedBoundary.FiniteMask
