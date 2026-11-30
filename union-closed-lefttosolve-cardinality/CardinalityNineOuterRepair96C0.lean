import CardinalityNineOuterRepair96Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP96_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (25, .score 4), (24, .score 5),
  (20, .score 7), (900, .known 511), (628, .known 510), (628, .known 509), (628, .known 507),
  (800, .known 503), (397, .fixed 127 true)]

def nineOuterRepairCase96_0 : NineOuterCase nineOuterRepairShape96 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP96_0 (lpPass_from_nineFast nineOuterRepairShape96 (shapeKnown 9 nineOuterRepairShape96)
    (outerFixed nineOuterRepairShape96 127 none) nineOuterRepairLP96_0 nineOuterRepairMask96 nineOuterRepairMask96OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP96_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (24, .score 4), (22, .score 5),
  (22, .score 7), (900, .known 511), (615, .known 510), (615, .known 509), (615, .known 507),
  (800, .known 503), (345, .fixed 487 true)]

def nineOuterRepairCase96_1 : NineOuterCase nineOuterRepairShape96 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP96_1 (lpPass_from_nineFast nineOuterRepairShape96 (shapeKnown 9 nineOuterRepairShape96)
    (outerFixed nineOuterRepairShape96 487 none) nineOuterRepairLP96_1 nineOuterRepairMask96 nineOuterRepairMask96OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP96_2 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (1, .score 2), (33, .score 4), (22, .score 5),
  (22, .score 7), (900, .known 511), (605, .known 510), (605, .known 509), (777, .known 507),
  (800, .known 503), (680, .fixed 499 true)]

def nineOuterRepairCase96_2 : NineOuterCase nineOuterRepairShape96 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP96_2 (lpPass_from_nineFast nineOuterRepairShape96 (shapeKnown 9 nineOuterRepairShape96)
    (outerFixed nineOuterRepairShape96 499 none) nineOuterRepairLP96_2 nineOuterRepairMask96 nineOuterRepairMask96OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP96_3 : ShapeLPCombo 9 := [
  (13, .score 0), (9, .score 1), (33, .score 4), (22, .score 5), (22, .score 7),
  (900, .known 511), (582, .known 510), (640, .known 509), (800, .known 507), (800, .known 503),
  (559, .fixed 505 true)]

def nineOuterRepairCase96_3 : NineOuterCase nineOuterRepairShape96 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP96_3 (lpPass_from_nineFast nineOuterRepairShape96 (shapeKnown 9 nineOuterRepairShape96)
    (outerFixed nineOuterRepairShape96 505 none) nineOuterRepairLP96_3 nineOuterRepairMask96 nineOuterRepairMask96OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
