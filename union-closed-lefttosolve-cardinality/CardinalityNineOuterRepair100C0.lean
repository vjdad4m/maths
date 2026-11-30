import CardinalityNineOuterRepair100Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP100_0 : ShapeLPCombo 9 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (19, .score 4), (19, .score 5),
  (36, .score 8), (900, .known 511), (658, .known 510), (658, .known 509), (658, .known 507),
  (800, .known 503), (700, .fixed 319 true)]

def nineOuterRepairCase100_0 : NineOuterCase nineOuterRepairShape100 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP100_0 (lpPass_from_nineFast nineOuterRepairShape100 (shapeKnown 9 nineOuterRepairShape100)
    (outerFixed nineOuterRepairShape100 319 none) nineOuterRepairLP100_0 nineOuterRepairMask100 nineOuterRepairMask100OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP100_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (22, .score 4), (13, .score 5),
  (34, .score 8), (900, .known 511), (622, .known 510), (622, .known 509), (622, .known 507),
  (800, .known 503), (504, .fixed 471 true)]

def nineOuterRepairCase100_1 : NineOuterCase nineOuterRepairShape100 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP100_1 (lpPass_from_nineFast nineOuterRepairShape100 (shapeKnown 9 nineOuterRepairShape100)
    (outerFixed nineOuterRepairShape100 471 none) nineOuterRepairLP100_1 nineOuterRepairMask100 nineOuterRepairMask100OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP100_2 : ShapeLPCombo 9 := [
  (11, .score 0), (10, .score 1), (2, .score 2), (22, .score 4), (22, .score 5),
  (34, .score 8), (900, .known 511), (616, .known 510), (628, .known 509), (773, .known 507),
  (800, .known 503), (676, .fixed 499 true)]

def nineOuterRepairCase100_2 : NineOuterCase nineOuterRepairShape100 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP100_2 (lpPass_from_nineFast nineOuterRepairShape100 (shapeKnown 9 nineOuterRepairShape100)
    (outerFixed nineOuterRepairShape100 499 none) nineOuterRepairLP100_2 nineOuterRepairMask100 nineOuterRepairMask100OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP100_3 : ShapeLPCombo 9 := [
  (12, .score 0), (9, .score 1), (2, .score 2), (22, .score 4), (22, .score 5),
  (34, .score 8), (900, .known 511), (600, .known 510), (645, .known 509), (771, .known 507),
  (800, .known 503), (538, .fixed 505 true)]

def nineOuterRepairCase100_3 : NineOuterCase nineOuterRepairShape100 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP100_3 (lpPass_from_nineFast nineOuterRepairShape100 (shapeKnown 9 nineOuterRepairShape100)
    (outerFixed nineOuterRepairShape100 505 none) nineOuterRepairLP100_3 nineOuterRepairMask100 nineOuterRepairMask100OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
