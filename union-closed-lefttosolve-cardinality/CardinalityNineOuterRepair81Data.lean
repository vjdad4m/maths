import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape81 : OmissionShape := [(1,0), (1,1), (1,1), (4,0)]
def nineOuterRepairMask81 : ℕ := 12776658061942519972048219085514401505682006822999063615589303985585869421419603197391489472724698076817925511241085137164098544128051132665392075783536769
theorem nineOuterRepairMask81OK : binaryLPSlots 9 nineOuterRepairShape81 nineOuterRepairMask81 := by decide +kernel

end UnionClosedBoundary.FiniteMask
