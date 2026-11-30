import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape126 : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (1,2)]
def nineOuterRepairMask126 : ℕ := 13358706318482801805028379192045162608656616108460651660794183565892482148371818193080130454366290148886980295904161484256140001798983742416330847558887425
theorem nineOuterRepairMask126OK : binaryLPSlots 9 nineOuterRepairShape126 nineOuterRepairMask126 := by decide +kernel

end UnionClosedBoundary.FiniteMask
