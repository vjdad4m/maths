import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape53 : OmissionShape := [(1,0), (1,0), (3,4)]
def nineOuterRepairMask53 : ℕ := 12569819981147413046493112773514497470355439868216896355702081990235868172833154462636044314434100634711486106219762972964370431664805884978927741914054657
theorem nineOuterRepairMask53OK : binaryLPSlots 9 nineOuterRepairShape53 nineOuterRepairMask53 := by decide +kernel

end UnionClosedBoundary.FiniteMask
