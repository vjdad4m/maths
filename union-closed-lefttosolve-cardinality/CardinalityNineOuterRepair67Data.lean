import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape67 : OmissionShape := [(1,1), (1,1), (1,1), (2,1)]
def nineOuterRepairMask67 : ℕ := 11577545476018428230396975301915029087722262878179576892019633764703772706416234359073737427254857270478596936661623108513398872648066421997950988743395329
theorem nineOuterRepairMask67OK : binaryLPSlots 9 nineOuterRepairShape67 nineOuterRepairMask67 := by decide +kernel

end UnionClosedBoundary.FiniteMask
