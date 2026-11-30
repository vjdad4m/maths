import CardinalityNineOuterRepair15Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP15_0 : ShapeLPCombo 9 := [
  (46, .score 4), (54, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase15_0 : NineOuterCase nineOuterRepairShape15 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP15_0 (lpPass_from_nineFast nineOuterRepairShape15 (shapeKnown 9 nineOuterRepairShape15)
    (outerFixed nineOuterRepairShape15 508 none) nineOuterRepairLP15_0 nineOuterRepairMask15 nineOuterRepairMask15OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
