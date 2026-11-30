import CardinalityNineOuterRepair77Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP77_0 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (15, .score 3), (15, .score 4), (15, .score 5),
  (29, .score 8), (900, .known 511), (587, .known 510), (587, .known 509), (800, .known 507),
  (700, .fixed 319 true)]

def nineOuterRepairCase77_0 : NineOuterCase nineOuterRepairShape77 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP77_0 (lpPass_from_nineFast nineOuterRepairShape77 (shapeKnown 9 nineOuterRepairShape77)
    (outerFixed nineOuterRepairShape77 319 none) nineOuterRepairLP77_0 nineOuterRepairMask77 nineOuterRepairMask77OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP77_1 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (15, .score 3), (15, .score 4), (15, .score 5),
  (29, .score 8), (900, .known 511), (586, .known 510), (586, .known 509), (800, .known 507),
  (474, .fixed 475 true)]

def nineOuterRepairCase77_1 : NineOuterCase nineOuterRepairShape77 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP77_1 (lpPass_from_nineFast nineOuterRepairShape77 (shapeKnown 9 nineOuterRepairShape77)
    (outerFixed nineOuterRepairShape77 475 none) nineOuterRepairLP77_1 nineOuterRepairMask77 nineOuterRepairMask77OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP77_2 : ShapeLPCombo 9 := [
  (6, .score 0), (2, .score 1), (19, .score 3), (19, .score 4), (19, .score 5),
  (37, .score 8), (900, .known 511), (701, .known 510), (773, .known 509), (800, .known 507),
  (676, .fixed 505 true)]

def nineOuterRepairCase77_2 : NineOuterCase nineOuterRepairShape77 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP77_2 (lpPass_from_nineFast nineOuterRepairShape77 (shapeKnown 9 nineOuterRepairShape77)
    (outerFixed nineOuterRepairShape77 505 none) nineOuterRepairLP77_2 nineOuterRepairMask77 nineOuterRepairMask77OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP77_3 : ShapeLPCombo 9 := [
  (5, .score 0), (2, .score 1), (19, .score 3), (19, .score 4), (19, .score 5),
  (37, .score 8), (900, .known 511), (719, .known 510), (773, .known 509), (800, .known 507),
  (605, .fixed 508 true)]

def nineOuterRepairCase77_3 : NineOuterCase nineOuterRepairShape77 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP77_3 (lpPass_from_nineFast nineOuterRepairShape77 (shapeKnown 9 nineOuterRepairShape77)
    (outerFixed nineOuterRepairShape77 508 none) nineOuterRepairLP77_3 nineOuterRepairMask77 nineOuterRepairMask77OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
