import CardinalityNineOuterRepair28Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP28_0 : ShapeLPCombo 9 := [
  (45, .score 1), (12, .score 3), (43, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 507), (700, .fixed 491 true)]

def nineOuterRepairCase28_0 : NineOuterCase nineOuterRepairShape28 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP28_0 (lpPass_from_nineFast nineOuterRepairShape28 (shapeKnown 9 nineOuterRepairShape28)
    (outerFixed nineOuterRepairShape28 491 none) nineOuterRepairLP28_0 nineOuterRepairMask28 nineOuterRepairMask28OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP28_1 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (23, .score 4), (32, .score 5), (900, .known 511),
  (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase28_1 : NineOuterCase nineOuterRepairShape28 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP28_1 (lpPass_from_nineFast nineOuterRepairShape28 (shapeKnown 9 nineOuterRepairShape28)
    (outerFixed nineOuterRepairShape28 506 none) nineOuterRepairLP28_1 nineOuterRepairMask28 nineOuterRepairMask28OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP28_2 : ShapeLPCombo 9 := [
  (9, .score 1), (10, .score 3), (36, .score 4), (44, .score 5), (900, .known 511),
  (800, .known 510), (800, .known 507), (559, .fixed 508 true)]

def nineOuterRepairCase28_2 : NineOuterCase nineOuterRepairShape28 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP28_2 (lpPass_from_nineFast nineOuterRepairShape28 (shapeKnown 9 nineOuterRepairShape28)
    (outerFixed nineOuterRepairShape28 508 none) nineOuterRepairLP28_2 nineOuterRepairMask28 nineOuterRepairMask28OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
