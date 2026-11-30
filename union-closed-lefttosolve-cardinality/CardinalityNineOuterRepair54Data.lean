import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape54 : OmissionShape := [(1,1), (1,6)]
def nineOuterRepairMask54 : ℕ := 11577379249310727838676296585460587232095354313888654998658160209684951546715457572341604916636066581885505929549742482928987018773814074897291216899540993
theorem nineOuterRepairMask54OK : binaryLPSlots 9 nineOuterRepairShape54 nineOuterRepairMask54 := by decide +kernel

end UnionClosedBoundary.FiniteMask
