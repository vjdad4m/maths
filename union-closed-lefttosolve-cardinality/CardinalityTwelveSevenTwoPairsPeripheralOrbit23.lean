import CardinalityTwelveSevenTwoPairsPeripheralOrbit23Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit23Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK23 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires23, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix23 11 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires23_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires23_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK23Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK23Part0 b h

end UnionClosedBoundary.FiniteMask
