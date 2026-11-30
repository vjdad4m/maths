import CardinalityNineOuterRepair116Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP116_0 : ShapeLPCombo 9 := [
  (46, .score 0), (54, .score 4), (900, .known 511), (15, .known 510), (800, .known 509),
  (800, .known 507), (800, .known 503), (700, .fixed 499 true)]

def nineOuterRepairCase116_0 : NineOuterCase nineOuterRepairShape116 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP116_0 (lpPass_from_nineFast nineOuterRepairShape116 (shapeKnown 9 nineOuterRepairShape116)
    (outerFixed nineOuterRepairShape116 499 none) nineOuterRepairLP116_0 nineOuterRepairMask116 nineOuterRepairMask116OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
