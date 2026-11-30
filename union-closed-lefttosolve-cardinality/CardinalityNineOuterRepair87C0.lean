import CardinalityNineOuterRepair87Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP87_0 : ShapeLPCombo 9 := [
  (45, .score 3), (55, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (18, .fixed 499 true)]

def nineOuterRepairCase87_0 : NineOuterCase nineOuterRepairShape87 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP87_0 (lpPass_from_nineFast nineOuterRepairShape87 (shapeKnown 9 nineOuterRepairShape87)
    (outerFixed nineOuterRepairShape87 499 none) nineOuterRepairLP87_0 nineOuterRepairMask87 nineOuterRepairMask87OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP87_1 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase87_1 : NineOuterCase nineOuterRepairShape87 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP87_1 (lpPass_from_nineFast nineOuterRepairShape87 (shapeKnown 9 nineOuterRepairShape87)
    (outerFixed nineOuterRepairShape87 505 none) nineOuterRepairLP87_1 nineOuterRepairMask87 nineOuterRepairMask87OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP87_2 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase87_2 : NineOuterCase nineOuterRepairShape87 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP87_2 (lpPass_from_nineFast nineOuterRepairShape87 (shapeKnown 9 nineOuterRepairShape87)
    (outerFixed nineOuterRepairShape87 508 none) nineOuterRepairLP87_2 nineOuterRepairMask87 nineOuterRepairMask87OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
