import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape16 : OmissionShape := [(1,0), (1,0), (2,2), (3,0)]
def nineOuterRepairMask16 : ℕ := 12572888784843030191035781689714504031130566487250025323738377173489848318356411278798820838443134473302472809555546562463742397743479780225660591949742081
theorem nineOuterRepairMask16OK : binaryLPSlots 9 nineOuterRepairShape16 nineOuterRepairMask16 := by decide +kernel

end UnionClosedBoundary.FiniteMask
