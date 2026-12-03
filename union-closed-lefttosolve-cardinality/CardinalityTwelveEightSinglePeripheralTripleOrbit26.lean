import CardinalityTwelveEightSinglePeripheralTripleOrbit26Part0
import CardinalityTwelveEightSinglePeripheralTripleOrbit26Part1

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityTwelveEightSinglePeripheralTripleOrbitOK26 : ∀ b∈cardinalityTwelveEightSinglePeripheralTripleWires26, orbitChoiceValid cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix26 11 b := by
  intro b h
  change b ∈ (cardinalityTwelveEightSinglePeripheralTripleWires26_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires26_1) at h
  apply (List.mem_append.mp h).elim
  rotate_left
  · exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK26Part1 b
  intro h
  exact cardinalityTwelveEightSinglePeripheralTripleOrbitOK26Part0 b h

end UnionClosedBoundary.FiniteMask
