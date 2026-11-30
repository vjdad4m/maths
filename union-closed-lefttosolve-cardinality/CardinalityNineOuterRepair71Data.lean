import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape71 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (2,2)]
def nineOuterRepairMask71 : ℕ := 13355434476262139160231832965532467420350930480365166844126705051510467075041392394195925823946093709652953904300669707246198431620200455183884070705692801
theorem nineOuterRepairMask71OK : binaryLPSlots 9 nineOuterRepairShape71 nineOuterRepairMask71 := by decide +kernel

end UnionClosedBoundary.FiniteMask
