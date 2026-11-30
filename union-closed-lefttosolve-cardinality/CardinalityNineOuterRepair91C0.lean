import CardinalityNineOuterRepair91Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP91_0 : ShapeLPCombo 9 := [
  (27, .score 1), (27, .score 3), (14, .score 5), (14, .score 6), (14, .score 7),
  (3, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495),
  (652, .fixed 239 true)]

def nineOuterRepairCase91_0 : NineOuterCase nineOuterRepairShape91 where
  d := 239
  a := none
  proof := .leaf nineOuterRepairLP91_0 (lpPass_from_nineFast nineOuterRepairShape91 (shapeKnown 9 nineOuterRepairShape91)
    (outerFixed nineOuterRepairShape91 239 none) nineOuterRepairLP91_0 nineOuterRepairMask91 nineOuterRepairMask91OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP91_1 : ShapeLPCombo 9 := [
  (21, .score 1), (24, .score 3), (12, .score 5), (19, .score 6), (12, .score 7),
  (12, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495),
  (700, .fixed 491 true)]

def nineOuterRepairCase91_1 : NineOuterCase nineOuterRepairShape91 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP91_1 (lpPass_from_nineFast nineOuterRepairShape91 (shapeKnown 9 nineOuterRepairShape91)
    (outerFixed nineOuterRepairShape91 491 none) nineOuterRepairLP91_1 nineOuterRepairMask91 nineOuterRepairMask91OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP91_2 : ShapeLPCombo 9 := [
  (28, .score 1), (17, .score 3), (14, .score 5), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495),
  (450, .fixed 499 true)]

def nineOuterRepairCase91_2 : NineOuterCase nineOuterRepairShape91 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP91_2 (lpPass_from_nineFast nineOuterRepairShape91 (shapeKnown 9 nineOuterRepairShape91)
    (outerFixed nineOuterRepairShape91 499 none) nineOuterRepairLP91_2 nineOuterRepairMask91 nineOuterRepairMask91OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP91_3 : ShapeLPCombo 9 := [
  (21, .score 1), (24, .score 3), (12, .score 5), (19, .score 6), (12, .score 7),
  (12, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495),
  (700, .fixed 506 true)]

def nineOuterRepairCase91_3 : NineOuterCase nineOuterRepairShape91 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP91_3 (lpPass_from_nineFast nineOuterRepairShape91 (shapeKnown 9 nineOuterRepairShape91)
    (outerFixed nineOuterRepairShape91 506 none) nineOuterRepairLP91_3 nineOuterRepairMask91 nineOuterRepairMask91OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
