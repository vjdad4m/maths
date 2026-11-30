import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape62 : OmissionShape := [(1,0), (1,0), (1,1), (2,0), (3,0)]
def nineOuterRepairMask62 : ℕ := 13358502483911208921591454210049298833347138697029940335344615445922562094667757066161262406718648079967602982698827967273025829035312359734008357798864897
theorem nineOuterRepairMask62OK : binaryLPSlots 9 nineOuterRepairShape62 nineOuterRepairMask62 := by decide +kernel

end UnionClosedBoundary.FiniteMask
