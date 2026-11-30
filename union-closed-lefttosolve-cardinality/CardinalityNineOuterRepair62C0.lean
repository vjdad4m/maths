import CardinalityNineOuterRepair62Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP62_0 : ShapeLPCombo 9 := [
  (46, .score 3), (9, .score 4), (44, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (559, .fixed 463 true)]

def nineOuterRepairCase62_0 : NineOuterCase nineOuterRepairShape62 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP62_0 (lpPass_from_nineFast nineOuterRepairShape62 (shapeKnown 9 nineOuterRepairShape62)
    (outerFixed nineOuterRepairShape62 463 none) nineOuterRepairLP62_0 nineOuterRepairMask62 nineOuterRepairMask62OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP62_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (21, .score 3), (24, .score 4), (34, .score 6),
  (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507), (382, .fixed 499 true)]

def nineOuterRepairCase62_1 : NineOuterCase nineOuterRepairShape62 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP62_1 (lpPass_from_nineFast nineOuterRepairShape62 (shapeKnown 9 nineOuterRepairShape62)
    (outerFixed nineOuterRepairShape62 499 none) nineOuterRepairLP62_1 nineOuterRepairMask62 nineOuterRepairMask62OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP62_2 : ShapeLPCombo 9 := [
  (45, .score 3), (10, .score 4), (44, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase62_2 : NineOuterCase nineOuterRepairShape62 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP62_2 (lpPass_from_nineFast nineOuterRepairShape62 (shapeKnown 9 nineOuterRepairShape62)
    (outerFixed nineOuterRepairShape62 505 none) nineOuterRepairLP62_2 nineOuterRepairMask62 nineOuterRepairMask62OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP62_3 : ShapeLPCombo 9 := [
  (45, .score 3), (10, .score 4), (44, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase62_3 : NineOuterCase nineOuterRepairShape62 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP62_3 (lpPass_from_nineFast nineOuterRepairShape62 (shapeKnown 9 nineOuterRepairShape62)
    (outerFixed nineOuterRepairShape62 508 none) nineOuterRepairLP62_3 nineOuterRepairMask62 nineOuterRepairMask62OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
