import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape68 : OmissionShape := [(1,1), (1,1), (1,1), (3,0)]
def nineOuterRepairMask68 : ℕ := 11577545476018428230396975301915029087722262878179576892017789355299408722206717529056437740491561262585745215118522800916005415669433093681122171334739969
theorem nineOuterRepairMask68OK : binaryLPSlots 9 nineOuterRepairShape68 nineOuterRepairMask68 := by decide +kernel

end UnionClosedBoundary.FiniteMask
