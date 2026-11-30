import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape74 : OmissionShape := [(1,0), (1,0), (1,2), (2,2)]
def nineOuterRepairMask74 : ℕ := 13358514518251822930807003304623309425550227887885615814255113135828236602316501803207602769795096177410689243658833918320985156913898147990103040186648577
theorem nineOuterRepairMask74OK : binaryLPSlots 9 nineOuterRepairShape74 nineOuterRepairMask74 := by decide +kernel

end UnionClosedBoundary.FiniteMask
