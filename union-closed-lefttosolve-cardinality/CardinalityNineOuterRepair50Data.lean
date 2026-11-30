import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape50 : OmissionShape := [(1,0), (1,5), (2,0)]
def nineOuterRepairMask50 : ℕ := 12737417533445467244595323748295553821058115122127100333782648523415503492003773940837222047257020304220435399151365418845617564827651119947165924191117313
theorem nineOuterRepairMask50OK : binaryLPSlots 9 nineOuterRepairShape50 nineOuterRepairMask50 := by decide +kernel

end UnionClosedBoundary.FiniteMask
