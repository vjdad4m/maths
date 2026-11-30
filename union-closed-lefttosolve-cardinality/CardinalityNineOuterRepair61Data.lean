import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape61 : OmissionShape := [(1,0), (1,0), (1,1), (2,0), (2,1)]
def nineOuterRepairMask61 : ℕ := 13358502483911208921591454210049298833347138697029940335346743578147758266501994584022004273056730067112825683132446198699212498880806716060298923449837569
theorem nineOuterRepairMask61OK : binaryLPSlots 9 nineOuterRepairShape61 nineOuterRepairMask61 := by decide +kernel

end UnionClosedBoundary.FiniteMask
