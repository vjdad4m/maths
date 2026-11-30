import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape86 : OmissionShape := [(1,0), (1,0), (1,1), (3,2)]
def nineOuterRepairMask86 : ℕ := 13358502483911161462656951328397382987963695237154995400879613666266935811171888639370966600202782330228095999181667224628818025110861802714645284224296961
theorem nineOuterRepairMask86OK : binaryLPSlots 9 nineOuterRepairShape86 nineOuterRepairMask86 := by decide +kernel

end UnionClosedBoundary.FiniteMask
