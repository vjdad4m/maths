import CardinalityTwelveSevenTiedPairTripleOrbit10Part0
import CardinalityTwelveSevenTiedPairTripleOrbit10Part1
import CardinalityTwelveSevenTiedPairTripleOrbit10Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTiedPairTripleOrbitOK10 : ∀ b∈cardinalityTwelveSevenTiedPairTripleWires10, orbitChoiceValid cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix10 403 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTiedPairTripleWires10_0 ++ cardinalityTwelveSevenTiedPairTripleWires10_1 ++ cardinalityTwelveSevenTiedPairTripleWires10_2) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK10Part2 b
  intro h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTiedPairTripleOrbitOK10Part1 b
  intro h
  exact cardinalityTwelveSevenTiedPairTripleOrbitOK10Part0 b h

end UnionClosedBoundary.FiniteMask
