import CardinalityTwelveSevenTiedPairTripleOrbit9Part0
import CardinalityTwelveSevenTiedPairTripleOrbit9Part1
import CardinalityTwelveSevenTiedPairTripleOrbit9Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK9 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires9, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix9 51 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires9_0 ++ cardinalityTwelveSevenTiedPairTripleWires9_1 ++ cardinalityTwelveSevenTiedPairTripleWires9_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK9Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK9Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK9Part0 b h

end UnionClosedBoundary.FiniteMask
