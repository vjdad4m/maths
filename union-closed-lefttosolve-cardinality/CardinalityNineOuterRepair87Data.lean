import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape87 : OmissionShape := [(1,0), (1,0), (1,1), (4,1)]
def nineOuterRepairMask87 : ℕ := 13358502483911161462656951328397380415249102649773869714331969367489816022295392713600091863186912793407938651020668320060114708499229774416174534803646465
theorem nineOuterRepairMask87OK : binaryLPSlots 9 nineOuterRepairShape87 nineOuterRepairMask87 := by decide +kernel

end UnionClosedBoundary.FiniteMask
