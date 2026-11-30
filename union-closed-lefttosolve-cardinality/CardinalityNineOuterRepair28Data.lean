import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape28 : OmissionShape := [(1,1), (1,2), (4,0)]
def nineOuterRepairMask28 : ℕ := 11577379249151579873366069530527407765517849802537081729422988472267909321163487420980022525357102231939896055487682930265814301858881026220586714991691777
theorem nineOuterRepairMask28OK : binaryLPSlots 9 nineOuterRepairShape28 nineOuterRepairMask28 := by decide +kernel

end UnionClosedBoundary.FiniteMask
