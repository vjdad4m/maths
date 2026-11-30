import CardinalityNineOuterRepair36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP36_0 : ShapeLPCombo 9 := [
  (4, .score 0), (21, .score 2), (21, .score 3), (18, .score 6), (18, .score 7),
  (18, .score 8), (900, .known 511), (734, .known 510), (800, .known 509), (700, .fixed 463 true)]

def nineOuterRepairCase36_0 : NineOuterCase nineOuterRepairShape36 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP36_0 (lpPass_from_nineFast nineOuterRepairShape36 (shapeKnown 9 nineOuterRepairShape36)
    (outerFixed nineOuterRepairShape36 463 none) nineOuterRepairLP36_0 nineOuterRepairMask36 nineOuterRepairMask36OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP36_1 : ShapeLPCombo 9 := [
  (6, .score 0), (21, .score 2), (18, .score 3), (18, .score 6), (18, .score 7),
  (18, .score 8), (900, .known 511), (690, .known 510), (800, .known 509), (427, .fixed 501 true)]

def nineOuterRepairCase36_1 : NineOuterCase nineOuterRepairShape36 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP36_1 (lpPass_from_nineFast nineOuterRepairShape36 (shapeKnown 9 nineOuterRepairShape36)
    (outerFixed nineOuterRepairShape36 501 none) nineOuterRepairLP36_1 nineOuterRepairMask36 nineOuterRepairMask36OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP36_2 : ShapeLPCombo 9 := [
  (4, .score 0), (21, .score 2), (21, .score 3), (18, .score 6), (18, .score 7),
  (18, .score 8), (900, .known 511), (734, .known 510), (800, .known 509), (642, .fixed 508 true)]

def nineOuterRepairCase36_2 : NineOuterCase nineOuterRepairShape36 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP36_2 (lpPass_from_nineFast nineOuterRepairShape36 (shapeKnown 9 nineOuterRepairShape36)
    (outerFixed nineOuterRepairShape36 508 none) nineOuterRepairLP36_2 nineOuterRepairMask36 nineOuterRepairMask36OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
