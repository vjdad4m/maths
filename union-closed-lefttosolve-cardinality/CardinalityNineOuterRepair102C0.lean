import CardinalityNineOuterRepair102Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP102_0 : ShapeLPCombo 9 := [
  (13, .score 0), (2, .score 1), (28, .score 3), (28, .score 5), (29, .score 8),
  (900, .known 511), (571, .known 510), (773, .known 509), (800, .known 507), (800, .known 495),
  (700, .fixed 319 true)]

def nineOuterRepairCase102_0 : NineOuterCase nineOuterRepairShape102 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP102_0 (lpPass_from_nineFast nineOuterRepairShape102 (shapeKnown 9 nineOuterRepairShape102)
    (outerFixed nineOuterRepairShape102 319 none) nineOuterRepairLP102_0 nineOuterRepairMask102 nineOuterRepairMask102OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP102_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (24, .score 3), (23, .score 5), (33, .score 8),
  (900, .known 511), (629, .known 510), (629, .known 509), (800, .known 507), (800, .known 495),
  (359, .fixed 463 true)]

def nineOuterRepairCase102_1 : NineOuterCase nineOuterRepairShape102 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP102_1 (lpPass_from_nineFast nineOuterRepairShape102 (shapeKnown 9 nineOuterRepairShape102)
    (outerFixed nineOuterRepairShape102 463 none) nineOuterRepairLP102_1 nineOuterRepairMask102 nineOuterRepairMask102OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP102_2 : ShapeLPCombo 9 := [
  (13, .score 0), (2, .score 1), (28, .score 3), (28, .score 5), (29, .score 8),
  (900, .known 511), (571, .known 510), (773, .known 509), (800, .known 507), (800, .known 495),
  (700, .fixed 491 true)]

def nineOuterRepairCase102_2 : NineOuterCase nineOuterRepairShape102 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP102_2 (lpPass_from_nineFast nineOuterRepairShape102 (shapeKnown 9 nineOuterRepairShape102)
    (outerFixed nineOuterRepairShape102 491 none) nineOuterRepairLP102_2 nineOuterRepairMask102 nineOuterRepairMask102OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP102_3 : ShapeLPCombo 9 := [
  (14, .score 0), (29, .score 3), (29, .score 5), (29, .score 8), (900, .known 511),
  (557, .known 510), (800, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 493 true)]

def nineOuterRepairCase102_3 : NineOuterCase nineOuterRepairShape102 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP102_3 (lpPass_from_nineFast nineOuterRepairShape102 (shapeKnown 9 nineOuterRepairShape102)
    (outerFixed nineOuterRepairShape102 493 none) nineOuterRepairLP102_3 nineOuterRepairMask102 nineOuterRepairMask102OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP102_4 : ShapeLPCombo 9 := [
  (14, .score 3), (43, .score 5), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 508 true)]

def nineOuterRepairCase102_4 : NineOuterCase nineOuterRepairShape102 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP102_4 (lpPass_from_nineFast nineOuterRepairShape102 (shapeKnown 9 nineOuterRepairShape102)
    (outerFixed nineOuterRepairShape102 508 none) nineOuterRepairLP102_4 nineOuterRepairMask102 nineOuterRepairMask102OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
