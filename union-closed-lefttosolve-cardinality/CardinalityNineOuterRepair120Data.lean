import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape120 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (2,0)]
def nineOuterRepairMask120 : ℕ := 13407604142197185022842399666194491034943958943588931451201259897765821625468061048800406228444420652443459917135444717094870578088609235232516588995870849
theorem nineOuterRepairMask120OK : binaryLPSlots 9 nineOuterRepairShape120 nineOuterRepairMask120 := by decide +kernel

end UnionClosedBoundary.FiniteMask
