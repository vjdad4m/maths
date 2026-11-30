import CardinalityNineOuterRepair70Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP70_0 : ShapeLPCombo 9 := [
  (19, .score 1), (19, .score 2), (19, .score 4), (19, .score 5), (19, .score 7),
  (7, .score 8), (900, .known 511), (800, .known 510), (800, .known 503), (800, .known 447),
  (589, .fixed 191 true)]

def nineOuterRepairCase70_0 : NineOuterCase nineOuterRepairShape70 where
  d := 191
  a := none
  proof := .leaf nineOuterRepairLP70_0 (lpPass_from_nineFast nineOuterRepairShape70 (shapeKnown 9 nineOuterRepairShape70)
    (outerFixed nineOuterRepairShape70 191 none) nineOuterRepairLP70_0 nineOuterRepairMask70 nineOuterRepairMask70OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP70_1 : ShapeLPCombo 9 := [
  (17, .score 1), (19, .score 2), (19, .score 4), (17, .score 5), (8, .score 7),
  (19, .score 8), (900, .known 511), (800, .known 510), (800, .known 503), (800, .known 447),
  (700, .fixed 439 true)]

def nineOuterRepairCase70_1 : NineOuterCase nineOuterRepairShape70 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP70_1 (lpPass_from_nineFast nineOuterRepairShape70 (shapeKnown 9 nineOuterRepairShape70)
    (outerFixed nineOuterRepairShape70 439 none) nineOuterRepairLP70_1 nineOuterRepairMask70 nineOuterRepairMask70OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
