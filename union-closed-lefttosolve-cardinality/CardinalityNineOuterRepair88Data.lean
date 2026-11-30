import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape88 : OmissionShape := [(1,0), (1,0), (1,1), (5,0)]
def nineOuterRepairMask88 : ℕ := 13358502483911161462656951328397380415249102649773869714331969367489816014765201566318945042401244496322946627506814677284177547885224171213567888059328513
theorem nineOuterRepairMask88OK : binaryLPSlots 9 nineOuterRepairShape88 nineOuterRepairMask88 := by decide +kernel

end UnionClosedBoundary.FiniteMask
