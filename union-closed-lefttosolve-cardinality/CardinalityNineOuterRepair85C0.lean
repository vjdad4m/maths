import CardinalityNineOuterRepair85Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP85_0 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (29, .score 3), (15, .score 6), (15, .score 7),
  (15, .score 8), (900, .known 511), (584, .known 510), (584, .known 509), (800, .known 507),
  (700, .fixed 463 true)]

def nineOuterRepairCase85_0 : NineOuterCase nineOuterRepairShape85 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP85_0 (lpPass_from_nineFast nineOuterRepairShape85 (shapeKnown 9 nineOuterRepairShape85)
    (outerFixed nineOuterRepairShape85 463 none) nineOuterRepairLP85_0 nineOuterRepairMask85 nineOuterRepairMask85OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP85_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (28, .score 3), (17, .score 6), (17, .score 7),
  (17, .score 8), (900, .known 511), (611, .known 510), (611, .known 509), (800, .known 507),
  (283, .fixed 499 true)]

def nineOuterRepairCase85_1 : NineOuterCase nineOuterRepairShape85 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP85_1 (lpPass_from_nineFast nineOuterRepairShape85 (shapeKnown 9 nineOuterRepairShape85)
    (outerFixed nineOuterRepairShape85 499 none) nineOuterRepairLP85_1 nineOuterRepairMask85 nineOuterRepairMask85OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP85_2 : ShapeLPCombo 9 := [
  (8, .score 0), (6, .score 1), (31, .score 3), (18, .score 6), (18, .score 7),
  (18, .score 8), (900, .known 511), (663, .known 510), (690, .known 509), (800, .known 507),
  (603, .fixed 505 true)]

def nineOuterRepairCase85_2 : NineOuterCase nineOuterRepairShape85 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP85_2 (lpPass_from_nineFast nineOuterRepairShape85 (shapeKnown 9 nineOuterRepairShape85)
    (outerFixed nineOuterRepairShape85 505 none) nineOuterRepairLP85_2 nineOuterRepairMask85 nineOuterRepairMask85OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP85_3 : ShapeLPCombo 9 := [
  (5, .score 0), (5, .score 1), (33, .score 3), (19, .score 6), (19, .score 7),
  (19, .score 8), (900, .known 511), (719, .known 510), (719, .known 509), (800, .known 507),
  (557, .fixed 508 true)]

def nineOuterRepairCase85_3 : NineOuterCase nineOuterRepairShape85 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP85_3 (lpPass_from_nineFast nineOuterRepairShape85 (shapeKnown 9 nineOuterRepairShape85)
    (outerFixed nineOuterRepairShape85 508 none) nineOuterRepairLP85_3 nineOuterRepairMask85 nineOuterRepairMask85OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
