import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape63 : OmissionShape := [(1,0), (1,0), (1,2), (2,0), (2,0)]
def nineOuterRepairMask63 : ℕ := 13358514518251822930807003304623309425550227887885615814255113135827741115093354014159519967139316172527096801793226879071046279237142571808455905103054849
theorem nineOuterRepairMask63OK : binaryLPSlots 9 nineOuterRepairShape63 nineOuterRepairMask63 := by decide +kernel

end UnionClosedBoundary.FiniteMask
