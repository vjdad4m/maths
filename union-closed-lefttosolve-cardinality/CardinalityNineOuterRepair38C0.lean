import CardinalityNineOuterRepair38Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP38_0 : ShapeLPCombo 9 := [
  (46, .score 2), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 501 true)]

def nineOuterRepairCase38_0 : NineOuterCase nineOuterRepairShape38 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP38_0 (lpPass_from_nineFast nineOuterRepairShape38 (shapeKnown 9 nineOuterRepairShape38)
    (outerFixed nineOuterRepairShape38 501 none) nineOuterRepairLP38_0 nineOuterRepairMask38 nineOuterRepairMask38OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP38_1 : ShapeLPCombo 9 := [
  (43, .score 2), (3, .score 3), (54, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase38_1 : NineOuterCase nineOuterRepairShape38 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP38_1 (lpPass_from_nineFast nineOuterRepairShape38 (shapeKnown 9 nineOuterRepairShape38)
    (outerFixed nineOuterRepairShape38 508 none) nineOuterRepairLP38_1 nineOuterRepairMask38 nineOuterRepairMask38OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
