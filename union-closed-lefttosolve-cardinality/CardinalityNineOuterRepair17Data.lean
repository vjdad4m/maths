import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape17 : OmissionShape := [(1,0), (1,0), (3,0), (3,1)]
def nineOuterRepairMask17 : ℕ := 12569819981147413035590531906541939191409400043034340931590406116376974413109586884739160656757089721829448115351433312858919168058572542214618384640770049
theorem nineOuterRepairMask17OK : binaryLPSlots 9 nineOuterRepairShape17 nineOuterRepairMask17 := by decide +kernel

end UnionClosedBoundary.FiniteMask
