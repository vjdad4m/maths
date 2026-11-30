import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape95 : OmissionShape := [(1,0), (1,0), (1,6)]
def nineOuterRepairMask95 : ℕ := 13358514518435455198472649906300677575500701440055585687561633323042107454631858944395143977776214944280193766267632183856376455691375608074554488193026049
theorem nineOuterRepairMask95OK : binaryLPSlots 9 nineOuterRepairShape95 nineOuterRepairMask95 := by decide +kernel

end UnionClosedBoundary.FiniteMask
