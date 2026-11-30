import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape127 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,2)]
def nineOuterRepairMask127 : ℕ := 13407807926820848549258032766993479225617699143782696595490421598858888757292309392977000540551347491882842722374134479987376659257192176816430484042606721
theorem nineOuterRepairMask127OK : binaryLPSlots 9 nineOuterRepairShape127 nineOuterRepairMask127 := by decide +kernel

end UnionClosedBoundary.FiniteMask
