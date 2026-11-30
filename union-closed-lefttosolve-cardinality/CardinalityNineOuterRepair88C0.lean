import CardinalityNineOuterRepair88Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP88_0 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (8, .fixed 499 true)]

def nineOuterRepairCase88_0 : NineOuterCase nineOuterRepairShape88 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP88_0 (lpPass_from_nineFast nineOuterRepairShape88 (shapeKnown 9 nineOuterRepairShape88)
    (outerFixed nineOuterRepairShape88 499 none) nineOuterRepairLP88_0 nineOuterRepairMask88 nineOuterRepairMask88OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP88_1 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase88_1 : NineOuterCase nineOuterRepairShape88 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP88_1 (lpPass_from_nineFast nineOuterRepairShape88 (shapeKnown 9 nineOuterRepairShape88)
    (outerFixed nineOuterRepairShape88 505 none) nineOuterRepairLP88_1 nineOuterRepairMask88 nineOuterRepairMask88OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP88_2 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase88_2 : NineOuterCase nineOuterRepairShape88 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP88_2 (lpPass_from_nineFast nineOuterRepairShape88 (shapeKnown 9 nineOuterRepairShape88)
    (outerFixed nineOuterRepairShape88 508 none) nineOuterRepairLP88_2 nineOuterRepairMask88 nineOuterRepairMask88OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
