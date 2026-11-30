import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape5 : OmissionShape := [(1,0), (1,1), (3,0), (3,0)]
def nineOuterRepairMask5 : ℕ := 12726942683500199767233091545098179907303989591800537749445887486176056848823493070281501130518810731267072751332499987349129443773083663550244862237343873
theorem nineOuterRepairMask5OK : binaryLPSlots 9 nineOuterRepairShape5 nineOuterRepairMask5 := by decide +kernel

end UnionClosedBoundary.FiniteMask
