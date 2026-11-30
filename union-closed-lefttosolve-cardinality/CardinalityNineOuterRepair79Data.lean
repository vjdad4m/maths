import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape79 : OmissionShape := [(1,0), (1,1), (1,1), (2,2)]
def nineOuterRepairMask79 : ℕ := 12776658061942519972048219085675665602353697850859129393171591784384862323712813400731819684415576875131941953692077146516063204756949863402741382456017025
theorem nineOuterRepairMask79OK : binaryLPSlots 9 nineOuterRepairShape79 nineOuterRepairMask79 := by decide +kernel

end UnionClosedBoundary.FiniteMask
