import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape129 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (4,0)]
def nineOuterRepairMask129 : ℕ := 13407807926820848549258032766824248897686199514843795235058590292862607070448175237982108678046597324626539887026659119732347259916498594267145367976470657
theorem nineOuterRepairMask129OK : binaryLPSlots 9 nineOuterRepairShape129 nineOuterRepairMask129 := by decide +kernel

end UnionClosedBoundary.FiniteMask
