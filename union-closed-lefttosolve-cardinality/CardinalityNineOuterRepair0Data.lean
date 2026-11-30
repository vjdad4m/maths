import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape0 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (2,0)]
def nineOuterRepairMask0 : ℕ := 12726943442085097317397393767154468953509032480997563958322517564845966268176324442328007559092666018529084745463744087687171453894260315450492584237990017
theorem nineOuterRepairMask0OK : binaryLPSlots 9 nineOuterRepairShape0 nineOuterRepairMask0 := by decide +kernel

end UnionClosedBoundary.FiniteMask
