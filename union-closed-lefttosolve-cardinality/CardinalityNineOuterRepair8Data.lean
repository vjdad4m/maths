import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape8 : OmissionShape := [(1,1), (1,1), (2,0), (2,1)]
def nineOuterRepairMask8 : ℕ := 11577368819389714398712593648709392322234186870759281623967177767728057164297899781068289781120493310926828311895105244713040317712461089807693209506203649
theorem nineOuterRepairMask8OK : binaryLPSlots 9 nineOuterRepairShape8 nineOuterRepairMask8 := by decide +kernel

end UnionClosedBoundary.FiniteMask
