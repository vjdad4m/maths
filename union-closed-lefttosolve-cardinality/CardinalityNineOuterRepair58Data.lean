import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape58 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (2,1)]
def nineOuterRepairMask58 : ℕ := 13355434476262139345575707660743655228378878525189386980840146869646237911683201611990147851953431690160135903025571136319586379812315074955997795422568577
theorem nineOuterRepairMask58OK : binaryLPSlots 9 nineOuterRepairShape58 nineOuterRepairMask58 := by decide +kernel

end UnionClosedBoundary.FiniteMask
