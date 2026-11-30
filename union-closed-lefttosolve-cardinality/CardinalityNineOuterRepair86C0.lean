import CardinalityNineOuterRepair86Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP86_0 : ShapeLPCombo 9 := [
  (13, .score 0), (3, .score 1), (30, .score 3), (27, .score 7), (27, .score 8),
  (900, .known 511), (579, .known 510), (756, .known 509), (800, .known 507), (252, .fixed 499 true)]

def nineOuterRepairCase86_0 : NineOuterCase nineOuterRepairShape86 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP86_0 (lpPass_from_nineFast nineOuterRepairShape86 (shapeKnown 9 nineOuterRepairShape86)
    (outerFixed nineOuterRepairShape86 499 none) nineOuterRepairLP86_0 nineOuterRepairMask86 nineOuterRepairMask86OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP86_1 : ShapeLPCombo 9 := [
  (1, .score 0), (44, .score 3), (42, .score 7), (13, .score 8), (900, .known 511),
  (783, .known 510), (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase86_1 : NineOuterCase nineOuterRepairShape86 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP86_1 (lpPass_from_nineFast nineOuterRepairShape86 (shapeKnown 9 nineOuterRepairShape86)
    (outerFixed nineOuterRepairShape86 505 none) nineOuterRepairLP86_1 nineOuterRepairMask86 nineOuterRepairMask86OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP86_2 : ShapeLPCombo 9 := [
  (45, .score 3), (43, .score 7), (12, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase86_2 : NineOuterCase nineOuterRepairShape86 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP86_2 (lpPass_from_nineFast nineOuterRepairShape86 (shapeKnown 9 nineOuterRepairShape86)
    (outerFixed nineOuterRepairShape86 508 none) nineOuterRepairLP86_2 nineOuterRepairMask86 nineOuterRepairMask86OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
