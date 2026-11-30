import CardinalityNineOuterRepair123Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP123_0 : ShapeLPCombo 9 := [
  (8, .score 0), (9, .score 1), (18, .score 2), (9, .score 3), (29, .score 5),
  (27, .score 6), (900, .known 511), (662, .known 510), (640, .known 509), (502, .known 507),
  (640, .known 503), (800, .known 495), (271, .fixed 463 true)]

def nineOuterRepairCase123_0 : NineOuterCase nineOuterRepairShape123 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP123_0 (lpPass_from_nineFast nineOuterRepairShape123 (shapeKnown 9 nineOuterRepairShape123)
    (outerFixed nineOuterRepairShape123 463 none) nineOuterRepairLP123_0 nineOuterRepairMask123 nineOuterRepairMask123OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP123_1 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (37, .score 5), (35, .score 6),
  (900, .known 511), (640, .known 510), (640, .known 509), (640, .known 507), (800, .known 503),
  (800, .known 495), (700, .fixed 487 true)]

def nineOuterRepairCase123_1 : NineOuterCase nineOuterRepairShape123 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP123_1 (lpPass_from_nineFast nineOuterRepairShape123 (shapeKnown 9 nineOuterRepairShape123)
    (outerFixed nineOuterRepairShape123 487 none) nineOuterRepairLP123_1 nineOuterRepairMask123 nineOuterRepairMask123OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP123_2 : ShapeLPCombo 9 := [
  (5, .score 0), (5, .score 1), (5, .score 2), (5, .score 3), (41, .score 5),
  (40, .score 6), (900, .known 511), (720, .known 510), (720, .known 509), (720, .known 507),
  (720, .known 503), (800, .known 495), (559, .fixed 499 true)]

def nineOuterRepairCase123_2 : NineOuterCase nineOuterRepairShape123 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP123_2 (lpPass_from_nineFast nineOuterRepairShape123 (shapeKnown 9 nineOuterRepairShape123)
    (outerFixed nineOuterRepairShape123 499 none) nineOuterRepairLP123_2 nineOuterRepairMask123 nineOuterRepairMask123OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
