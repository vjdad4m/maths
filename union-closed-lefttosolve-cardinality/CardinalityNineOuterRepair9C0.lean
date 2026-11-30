import CardinalityNineOuterRepair9Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP9_0 : ShapeLPCombo 9 := [
  (29, .score 1), (29, .score 3), (16, .score 4), (27, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 507), (462, .fixed 463 true)]

def nineOuterRepairCase9_0 : NineOuterCase nineOuterRepairShape9 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP9_0 (lpPass_from_nineFast nineOuterRepairShape9 (shapeKnown 9 nineOuterRepairShape9)
    (outerFixed nineOuterRepairShape9 463 none) nineOuterRepairLP9_0 nineOuterRepairMask9 nineOuterRepairMask9OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP9_1 : ShapeLPCombo 9 := [
  (28, .score 1), (27, .score 3), (17, .score 4), (27, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 507), (291, .fixed 499 true)]

def nineOuterRepairCase9_1 : NineOuterCase nineOuterRepairShape9 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP9_1 (lpPass_from_nineFast nineOuterRepairShape9 (shapeKnown 9 nineOuterRepairShape9)
    (outerFixed nineOuterRepairShape9 499 none) nineOuterRepairLP9_1 nineOuterRepairMask9 nineOuterRepairMask9OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP9_2 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (18, .score 4), (27, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase9_2 : NineOuterCase nineOuterRepairShape9 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP9_2 (lpPass_from_nineFast nineOuterRepairShape9 (shapeKnown 9 nineOuterRepairShape9)
    (outerFixed nineOuterRepairShape9 506 none) nineOuterRepairLP9_2 nineOuterRepairMask9 nineOuterRepairMask9OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
