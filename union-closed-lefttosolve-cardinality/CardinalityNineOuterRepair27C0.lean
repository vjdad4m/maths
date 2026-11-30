import CardinalityNineOuterRepair27Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP27_0 : ShapeLPCombo 9 := [
  (43, .score 1), (14, .score 3), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 507), (700, .fixed 491 true)]

def nineOuterRepairCase27_0 : NineOuterCase nineOuterRepairShape27 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP27_0 (lpPass_from_nineFast nineOuterRepairShape27 (shapeKnown 9 nineOuterRepairShape27)
    (outerFixed nineOuterRepairShape27 491 none) nineOuterRepairLP27_0 nineOuterRepairMask27 nineOuterRepairMask27OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP27_1 : ShapeLPCombo 9 := [
  (24, .score 1), (21, .score 3), (21, .score 4), (33, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase27_1 : NineOuterCase nineOuterRepairShape27 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP27_1 (lpPass_from_nineFast nineOuterRepairShape27 (shapeKnown 9 nineOuterRepairShape27)
    (outerFixed nineOuterRepairShape27 506 none) nineOuterRepairLP27_1 nineOuterRepairMask27 nineOuterRepairMask27OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP27_2 : ShapeLPCombo 9 := [
  (10, .score 1), (35, .score 3), (10, .score 4), (44, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (548, .fixed 508 true)]

def nineOuterRepairCase27_2 : NineOuterCase nineOuterRepairShape27 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP27_2 (lpPass_from_nineFast nineOuterRepairShape27 (shapeKnown 9 nineOuterRepairShape27)
    (outerFixed nineOuterRepairShape27 508 none) nineOuterRepairLP27_2 nineOuterRepairMask27 nineOuterRepairMask27OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
