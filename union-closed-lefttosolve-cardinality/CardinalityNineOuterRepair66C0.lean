import CardinalityNineOuterRepair66Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP66_0 : ShapeLPCombo 9 := [
  (6, .score 0), (19, .score 2), (19, .score 3), (19, .score 5), (19, .score 6),
  (17, .score 7), (900, .known 511), (692, .known 510), (800, .known 509), (800, .known 495),
  (438, .fixed 127 true)]

def nineOuterRepairCase66_0 : NineOuterCase nineOuterRepairShape66 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP66_0 (lpPass_from_nineFast nineOuterRepairShape66 (shapeKnown 9 nineOuterRepairShape66)
    (outerFixed nineOuterRepairShape66 127 none) nineOuterRepairLP66_0 nineOuterRepairMask66 nineOuterRepairMask66OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP66_1 : ShapeLPCombo 9 := [
  (6, .score 0), (19, .score 2), (19, .score 3), (19, .score 5), (17, .score 6),
  (19, .score 7), (900, .known 511), (692, .known 510), (800, .known 509), (800, .known 495),
  (438, .fixed 431 true)]

def nineOuterRepairCase66_1 : NineOuterCase nineOuterRepairShape66 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP66_1 (lpPass_from_nineFast nineOuterRepairShape66 (shapeKnown 9 nineOuterRepairShape66)
    (outerFixed nineOuterRepairShape66 431 none) nineOuterRepairLP66_1 nineOuterRepairMask66 nineOuterRepairMask66OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP66_2 : ShapeLPCombo 9 := [
  (7, .score 0), (19, .score 2), (19, .score 3), (19, .score 5), (19, .score 6),
  (19, .score 7), (900, .known 511), (674, .known 510), (800, .known 509), (800, .known 495),
  (700, .fixed 493 true)]

def nineOuterRepairCase66_2 : NineOuterCase nineOuterRepairShape66 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP66_2 (lpPass_from_nineFast nineOuterRepairShape66 (shapeKnown 9 nineOuterRepairShape66)
    (outerFixed nineOuterRepairShape66 493 none) nineOuterRepairLP66_2 nineOuterRepairMask66 nineOuterRepairMask66OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP66_3 : ShapeLPCombo 9 := [
  (19, .score 2), (19, .score 3), (19, .score 5), (19, .score 6), (24, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 509), (800, .known 495), (700, .fixed 494 true)]

def nineOuterRepairCase66_3 : NineOuterCase nineOuterRepairShape66 where
  d := 494
  a := none
  proof := .leaf nineOuterRepairLP66_3 (lpPass_from_nineFast nineOuterRepairShape66 (shapeKnown 9 nineOuterRepairShape66)
    (outerFixed nineOuterRepairShape66 494 none) nineOuterRepairLP66_3 nineOuterRepairMask66 nineOuterRepairMask66OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
