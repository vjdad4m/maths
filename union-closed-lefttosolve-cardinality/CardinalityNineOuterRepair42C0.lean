import CardinalityNineOuterRepair42Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP42_0 : ShapeLPCombo 9 := [
  (29, .score 1), (29, .score 3), (14, .score 6), (14, .score 7), (14, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 463 true)]

def nineOuterRepairCase42_0 : NineOuterCase nineOuterRepairShape42 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP42_0 (lpPass_from_nineFast nineOuterRepairShape42 (shapeKnown 9 nineOuterRepairShape42)
    (outerFixed nineOuterRepairShape42 463 none) nineOuterRepairLP42_0 nineOuterRepairMask42 nineOuterRepairMask42OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP42_1 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (15, .score 6), (15, .score 7), (15, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (287, .fixed 499 true)]

def nineOuterRepairCase42_1 : NineOuterCase nineOuterRepairShape42 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP42_1 (lpPass_from_nineFast nineOuterRepairShape42 (shapeKnown 9 nineOuterRepairShape42)
    (outerFixed nineOuterRepairShape42 499 none) nineOuterRepairLP42_1 nineOuterRepairMask42 nineOuterRepairMask42OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP42_2 : ShapeLPCombo 9 := [
  (29, .score 1), (29, .score 3), (14, .score 6), (14, .score 7), (14, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase42_2 : NineOuterCase nineOuterRepairShape42 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP42_2 (lpPass_from_nineFast nineOuterRepairShape42 (shapeKnown 9 nineOuterRepairShape42)
    (outerFixed nineOuterRepairShape42 506 none) nineOuterRepairLP42_2 nineOuterRepairMask42 nineOuterRepairMask42OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
