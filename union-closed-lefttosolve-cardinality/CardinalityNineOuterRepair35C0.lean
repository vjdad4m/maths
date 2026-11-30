import CardinalityNineOuterRepair35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP35_0 : ShapeLPCombo 9 := [
  (46, .score 2), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase35_0 : NineOuterCase nineOuterRepairShape35 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP35_0 (lpPass_from_nineFast nineOuterRepairShape35 (shapeKnown 9 nineOuterRepairShape35)
    (outerFixed nineOuterRepairShape35 508 none) nineOuterRepairLP35_0 nineOuterRepairMask35 nineOuterRepairMask35OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
