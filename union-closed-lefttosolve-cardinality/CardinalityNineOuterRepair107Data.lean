import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape107 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,2)]
def nineOuterRepairMask107 : ℕ := 13407604139075483921285168176326315755558295374664340448597955775717455209890554852125712312082066348761325645261008157914453786776114388016303844301996161
theorem nineOuterRepairMask107OK : binaryLPSlots 9 nineOuterRepairShape107 nineOuterRepairMask107 := by decide +kernel

end UnionClosedBoundary.FiniteMask
