import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape64 : OmissionShape := [(1,0), (1,1), (1,2), (2,1)]
def nineOuterRepairMask64 : ℕ := 12776658061954095235610440254389382747040612968218871721898193062229502850568712464500849148920865564556766313889472278031655481260062054792898892982648961
theorem nineOuterRepairMask64OK : binaryLPSlots 9 nineOuterRepairShape64 nineOuterRepairMask64 := by decide +kernel

end UnionClosedBoundary.FiniteMask
