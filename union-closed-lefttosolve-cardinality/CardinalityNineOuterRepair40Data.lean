import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape40 : OmissionShape := [(1,0), (1,4), (2,1)]
def nineOuterRepairMask40 : ℕ := 12737417533445467244449956003436432442995532767985172801968684287081839750235020728889494817636889611492668777801939762181500040999143519750465983390687233
theorem nineOuterRepairMask40OK : binaryLPSlots 9 nineOuterRepairShape40 nineOuterRepairMask40 := by decide +kernel

end UnionClosedBoundary.FiniteMask
