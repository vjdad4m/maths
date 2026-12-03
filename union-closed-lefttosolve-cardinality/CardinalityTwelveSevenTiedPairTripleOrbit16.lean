import CardinalityTwelveSevenTiedPairTripleOrbit16Part0
import CardinalityTwelveSevenTiedPairTripleOrbit16Part1
import CardinalityTwelveSevenTiedPairTripleOrbit16Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK16 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires16, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix16 25 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires16_0 ++ cardinalityTwelveSevenTiedPairTripleWires16_1 ++ cardinalityTwelveSevenTiedPairTripleWires16_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK16Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK16Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK16Part0 b h

end UnionClosedBoundary.FiniteMask
