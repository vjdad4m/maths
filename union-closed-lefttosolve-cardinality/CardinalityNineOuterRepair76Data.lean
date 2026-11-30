import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape76 : OmissionShape := [(1,0), (1,0), (1,2), (4,0)]
def nineOuterRepairMask76 : ℕ := 13358514518251822930807003304454701267905211310619709687795755929539895370573254716515410606181271806084495448639634150306708809837170414869907748069836801
theorem nineOuterRepairMask76OK : binaryLPSlots 9 nineOuterRepairShape76 nineOuterRepairMask76 := by decide +kernel

end UnionClosedBoundary.FiniteMask
