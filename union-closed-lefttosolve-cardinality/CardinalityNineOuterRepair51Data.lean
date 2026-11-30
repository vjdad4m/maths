import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape51 : OmissionShape := [(1,2), (1,5)]
def nineOuterRepairMask51 : ℕ := 11199292869120256317636205042745089408771725026213085815668669094840864148890502923821973417185090313844106615366807674005686834492899009835304393507864705
theorem nineOuterRepairMask51OK : binaryLPSlots 9 nineOuterRepairShape51 nineOuterRepairMask51 := by decide +kernel

end UnionClosedBoundary.FiniteMask
