import CardinalityTwelveSevenTwoPairsPeripheralOrbit24Part0
import CardinalityTwelveSevenTwoPairsPeripheralOrbit24Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveSevenTwoPairsPeripheralOrbitOK24 : ∀ b∈cardinalityTwelveSevenTwoPairsPeripheralWires24, orbitChoiceValid cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix24 2057 b := by
  intro b h
  change b ∈ (cardinalityTwelveSevenTwoPairsPeripheralWires24_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires24_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK24Part1 b
  intro h
  exact cardinalityTwelveSevenTwoPairsPeripheralOrbitOK24Part0 b h

end UnionClosedBoundary.FiniteMask
