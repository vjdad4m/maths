import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape19 : OmissionShape := [(1,0), (1,1), (2,0), (2,2)]
def nineOuterRepairMask19 : ℕ := 12726943442085097317397393767154468953509032480997563958322517564846438336743072722481399816110904034265346328969599444596711660574557901236093985291763841
theorem nineOuterRepairMask19OK : binaryLPSlots 9 nineOuterRepairShape19 nineOuterRepairMask19 := by decide +kernel

end UnionClosedBoundary.FiniteMask
