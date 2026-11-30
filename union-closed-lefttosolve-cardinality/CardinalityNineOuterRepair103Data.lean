import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape103 : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (3,0)]
def nineOuterRepairMask103 : ℕ := 13358706318482801804304202271440418178141072551745665644635910794576240833315443302757428162105647610675859863598295539518467787310884338862876742329100289
theorem nineOuterRepairMask103OK : binaryLPSlots 9 nineOuterRepairShape103 nineOuterRepairMask103 := by decide +kernel

end UnionClosedBoundary.FiniteMask
