import CardinalityNineOuterRepair33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP33_0 : ShapeLPCombo 9 := [
  (13, .score 0), (3, .score 1), (30, .score 2), (27, .score 7), (27, .score 8),
  (900, .known 511), (579, .known 510), (756, .known 509), (252, .fixed 499 true)]

def nineOuterRepairCase33_0 : NineOuterCase nineOuterRepairShape33 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP33_0 (lpPass_from_nineFast nineOuterRepairShape33 (shapeKnown 9 nineOuterRepairShape33)
    (outerFixed nineOuterRepairShape33 499 none) nineOuterRepairLP33_0 nineOuterRepairMask33 nineOuterRepairMask33OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP33_1 : ShapeLPCombo 9 := [
  (44, .score 2), (43, .score 7), (13, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase33_1 : NineOuterCase nineOuterRepairShape33 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP33_1 (lpPass_from_nineFast nineOuterRepairShape33 (shapeKnown 9 nineOuterRepairShape33)
    (outerFixed nineOuterRepairShape33 508 none) nineOuterRepairLP33_1 nineOuterRepairMask33 nineOuterRepairMask33OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
