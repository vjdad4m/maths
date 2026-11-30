import CardinalityNineOuterRepair44Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP44_0 : ShapeLPCombo 9 := [
  (46, .score 1), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 507),
  (700, .fixed 499 true)]

def nineOuterRepairCase44_0 : NineOuterCase nineOuterRepairShape44 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP44_0 (lpPass_from_nineFast nineOuterRepairShape44 (shapeKnown 9 nineOuterRepairShape44)
    (outerFixed nineOuterRepairShape44 499 none) nineOuterRepairLP44_0 nineOuterRepairMask44 nineOuterRepairMask44OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
