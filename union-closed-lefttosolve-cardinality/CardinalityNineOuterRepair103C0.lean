import CardinalityNineOuterRepair103Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP103_0 : ShapeLPCombo 9 := [
  (2, .score 0), (2, .score 1), (42, .score 3), (13, .score 5), (41, .score 6),
  (900, .known 511), (773, .known 510), (773, .known 509), (800, .known 507), (800, .known 495),
  (501, .fixed 463 true)]

def nineOuterRepairCase103_0 : NineOuterCase nineOuterRepairShape103 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP103_0 (lpPass_from_nineFast nineOuterRepairShape103 (shapeKnown 9 nineOuterRepairShape103)
    (outerFixed nineOuterRepairShape103 463 none) nineOuterRepairLP103_0 nineOuterRepairMask103 nineOuterRepairMask103OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP103_1 : ShapeLPCombo 9 := [
  (16, .score 0), (29, .score 3), (29, .score 5), (27, .score 6), (900, .known 511),
  (530, .known 510), (800, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 491 true)]

def nineOuterRepairCase103_1 : NineOuterCase nineOuterRepairShape103 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP103_1 (lpPass_from_nineFast nineOuterRepairShape103 (shapeKnown 9 nineOuterRepairShape103)
    (outerFixed nineOuterRepairShape103 491 none) nineOuterRepairLP103_1 nineOuterRepairMask103 nineOuterRepairMask103OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP103_2 : ShapeLPCombo 9 := [
  (16, .score 0), (29, .score 3), (29, .score 5), (27, .score 6), (900, .known 511),
  (530, .known 510), (800, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 493 true)]

def nineOuterRepairCase103_2 : NineOuterCase nineOuterRepairShape103 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP103_2 (lpPass_from_nineFast nineOuterRepairShape103 (shapeKnown 9 nineOuterRepairShape103)
    (outerFixed nineOuterRepairShape103 493 none) nineOuterRepairLP103_2 nineOuterRepairMask103 nineOuterRepairMask103OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP103_3 : ShapeLPCombo 9 := [
  (13, .score 3), (44, .score 5), (43, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 508 true)]

def nineOuterRepairCase103_3 : NineOuterCase nineOuterRepairShape103 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP103_3 (lpPass_from_nineFast nineOuterRepairShape103 (shapeKnown 9 nineOuterRepairShape103)
    (outerFixed nineOuterRepairShape103 508 none) nineOuterRepairLP103_3 nineOuterRepairMask103 nineOuterRepairMask103OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
