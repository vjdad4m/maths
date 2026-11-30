import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairShape26 : OmissionShape := [(1,1), (1,2), (2,2)]
def nineOuterRepairMask26 : ℕ := 11577379249151579873366069530673534835471610568674681108459460845704452572484655357758845860967464424260494537569203393600661783071106760632401916393424897
theorem nineOuterRepairMask26OK : binaryLPSlots 9 nineOuterRepairShape26 nineOuterRepairMask26 := by decide +kernel

end UnionClosedBoundary.FiniteMask
