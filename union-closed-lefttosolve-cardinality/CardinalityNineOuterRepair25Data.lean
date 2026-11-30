import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape25 : OmissionShape := [(1,0), (1,3), (4,0)]
def nineOuterRepairMask25 : ℕ := 12737417532821117534532125302019234375146764268413054080304389141363844436644795280197827459234497035692831871045196362086784864092259646313254313556713473
theorem nineOuterRepairMask25OK : binaryLPSlots 9 nineOuterRepairShape25 nineOuterRepairMask25 := by decide +kernel

end UnionClosedBoundary.FiniteMask
