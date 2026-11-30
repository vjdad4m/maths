import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape85 : OmissionShape := [(1,0), (1,0), (1,1), (2,3)]
def nineOuterRepairMask85 : ℕ := 13358502483911208921591454210049301406061731284411066161359397268119584810974991421848019735799032077338376249089709290360602452356280871107181278100776961
theorem nineOuterRepairMask85OK : binaryLPSlots 9 nineOuterRepairShape85 nineOuterRepairMask85 := by decide +kernel

end UnionClosedBoundary.FiniteMask
