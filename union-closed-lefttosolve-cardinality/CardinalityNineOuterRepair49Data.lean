import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape49 : OmissionShape := [(1,0), (1,1), (3,3)]
def nineOuterRepairMask49 : ℕ := 12726942683500199767233091545098179916839275091328001719334324053103671629618322654616329663672551188766757058466065985260069082927503441039080374124150913
theorem nineOuterRepairMask49OK : binaryLPSlots 9 nineOuterRepairShape49 nineOuterRepairMask49 := by decide +kernel

end UnionClosedBoundary.FiniteMask
