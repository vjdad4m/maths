import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape138 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,0)]
def nineOuterRepairMask138 : ℕ := 13407807929942597099574024998205846127400561808199604419299003363521476802463387498260943404831006840881540414643491969913292192011263615313596363819247745
theorem nineOuterRepairMask138OK : binaryLPSlots 9 nineOuterRepairShape138 nineOuterRepairMask138 := by decide +kernel

end UnionClosedBoundary.FiniteMask
