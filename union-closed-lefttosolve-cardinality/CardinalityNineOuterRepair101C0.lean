import CardinalityNineOuterRepair101Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP101_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (28, .score 4), (18, .score 5),
  (28, .score 6), (900, .known 511), (651, .known 510), (651, .known 509), (651, .known 507),
  (800, .known 503), (427, .fixed 471 true)]

def nineOuterRepairCase101_0 : NineOuterCase nineOuterRepairShape101 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP101_0 (lpPass_from_nineFast nineOuterRepairShape101 (shapeKnown 9 nineOuterRepairShape101)
    (outerFixed nineOuterRepairShape101 471 none) nineOuterRepairLP101_0 nineOuterRepairMask101 nineOuterRepairMask101OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP101_1 : ShapeLPCombo 9 := [
  (12, .score 0), (10, .score 1), (23, .score 4), (23, .score 5), (33, .score 6),
  (900, .known 511), (603, .known 510), (628, .known 509), (800, .known 507), (800, .known 503),
  (700, .fixed 499 true)]

def nineOuterRepairCase101_1 : NineOuterCase nineOuterRepairShape101 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP101_1 (lpPass_from_nineFast nineOuterRepairShape101 (shapeKnown 9 nineOuterRepairShape101)
    (outerFixed nineOuterRepairShape101 499 none) nineOuterRepairLP101_1 nineOuterRepairMask101 nineOuterRepairMask101OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP101_2 : ShapeLPCombo 9 := [
  (11, .score 0), (9, .score 1), (1, .score 2), (23, .score 4), (23, .score 5),
  (32, .score 6), (900, .known 511), (613, .known 510), (640, .known 509), (783, .known 507),
  (800, .known 503), (544, .fixed 505 true)]

def nineOuterRepairCase101_2 : NineOuterCase nineOuterRepairShape101 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP101_2 (lpPass_from_nineFast nineOuterRepairShape101 (shapeKnown 9 nineOuterRepairShape101)
    (outerFixed nineOuterRepairShape101 505 none) nineOuterRepairLP101_2 nineOuterRepairMask101 nineOuterRepairMask101OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
