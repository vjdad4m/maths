import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape128 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (3,1)]
def nineOuterRepairMask128 : ℕ := 13407807926820848549258032766824248897686199514843795235058590292863104386063612879381061342296996196134836999906639156695988361072451404699347360969975937
theorem nineOuterRepairMask128OK : binaryLPSlots 9 nineOuterRepairShape128 nineOuterRepairMask128 := by decide +kernel

end UnionClosedBoundary.FiniteMask
