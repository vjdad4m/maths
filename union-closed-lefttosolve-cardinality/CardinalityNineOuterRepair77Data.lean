import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape77 : OmissionShape := [(1,0), (1,0), (1,3), (2,1)]
def nineOuterRepairMask77 : ℕ := 13358514518435455198429894687224465405507790281082097547110315227809559764062801922364624281537140561281251581229712617622341773059216641231200555704518657
theorem nineOuterRepairMask77OK : binaryLPSlots 9 nineOuterRepairShape77 nineOuterRepairMask77 := by decide +kernel

end UnionClosedBoundary.FiniteMask
