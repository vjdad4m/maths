import CardinalityNineOuterRepair122Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP122_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (25, .score 5),
  (34, .score 8), (900, .known 511), (628, .known 510), (628, .known 509), (628, .known 507),
  (628, .known 503), (800, .known 495), (700, .fixed 319 true)]

def nineOuterRepairCase122_0 : NineOuterCase nineOuterRepairShape122 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP122_0 (lpPass_from_nineFast nineOuterRepairShape122 (shapeKnown 9 nineOuterRepairShape122)
    (outerFixed nineOuterRepairShape122 319 none) nineOuterRepairLP122_0 nineOuterRepairMask122 nineOuterRepairMask122OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP122_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (24, .score 5),
  (33, .score 8), (900, .known 511), (618, .known 510), (618, .known 509), (618, .known 507),
  (618, .known 503), (800, .known 495), (340, .fixed 463 true)]

def nineOuterRepairCase122_1 : NineOuterCase nineOuterRepairShape122 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP122_1 (lpPass_from_nineFast nineOuterRepairShape122 (shapeKnown 9 nineOuterRepairShape122)
    (outerFixed nineOuterRepairShape122 463 none) nineOuterRepairLP122_1 nineOuterRepairMask122 nineOuterRepairMask122OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP122_2 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (1, .score 3), (35, .score 5),
  (36, .score 8), (900, .known 511), (645, .known 510), (645, .known 509), (645, .known 507),
  (783, .known 503), (800, .known 495), (685, .fixed 487 true)]

def nineOuterRepairCase122_2 : NineOuterCase nineOuterRepairShape122 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP122_2 (lpPass_from_nineFast nineOuterRepairShape122 (shapeKnown 9 nineOuterRepairShape122)
    (outerFixed nineOuterRepairShape122 487 none) nineOuterRepairLP122_2 nineOuterRepairMask122 nineOuterRepairMask122OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP122_3 : ShapeLPCombo 9 := [
  (6, .score 0), (6, .score 1), (5, .score 2), (5, .score 3), (38, .score 5),
  (39, .score 8), (900, .known 511), (697, .known 510), (697, .known 509), (714, .known 507),
  (714, .known 503), (800, .known 495), (548, .fixed 499 true)]

def nineOuterRepairCase122_3 : NineOuterCase nineOuterRepairShape122 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP122_3 (lpPass_from_nineFast nineOuterRepairShape122 (shapeKnown 9 nineOuterRepairShape122)
    (outerFixed nineOuterRepairShape122 499 none) nineOuterRepairLP122_3 nineOuterRepairMask122 nineOuterRepairMask122OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
