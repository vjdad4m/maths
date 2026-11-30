import CardinalityNineOuterRepair57Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP57_0 : ShapeLPCombo 9 := [
  (9, .score 0), (29, .score 2), (29, .score 4), (17, .score 5), (17, .score 7),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 503), (447, .fixed 127 true)]

def nineOuterRepairCase57_0 : NineOuterCase nineOuterRepairShape57 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP57_0 (lpPass_from_nineFast nineOuterRepairShape57 (shapeKnown 9 nineOuterRepairShape57)
    (outerFixed nineOuterRepairShape57 127 none) nineOuterRepairLP57_0 nineOuterRepairMask57 nineOuterRepairMask57OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP57_1 : ShapeLPCombo 9 := [
  (9, .score 0), (24, .score 2), (24, .score 4), (21, .score 5), (21, .score 7),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 503), (340, .fixed 487 true)]

def nineOuterRepairCase57_1 : NineOuterCase nineOuterRepairShape57 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP57_1 (lpPass_from_nineFast nineOuterRepairShape57 (shapeKnown 9 nineOuterRepairShape57)
    (outerFixed nineOuterRepairShape57 487 none) nineOuterRepairLP57_1 nineOuterRepairMask57 nineOuterRepairMask57OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP57_2 : ShapeLPCombo 9 := [
  (9, .score 0), (28, .score 2), (28, .score 4), (18, .score 5), (18, .score 7),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase57_2 : NineOuterCase nineOuterRepairShape57 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP57_2 (lpPass_from_nineFast nineOuterRepairShape57 (shapeKnown 9 nineOuterRepairShape57)
    (outerFixed nineOuterRepairShape57 501 none) nineOuterRepairLP57_2 nineOuterRepairMask57 nineOuterRepairMask57OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP57_3 : ShapeLPCombo 9 := [
  (29, .score 2), (29, .score 4), (17, .score 5), (26, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase57_3 : NineOuterCase nineOuterRepairShape57 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP57_3 (lpPass_from_nineFast nineOuterRepairShape57 (shapeKnown 9 nineOuterRepairShape57)
    (outerFixed nineOuterRepairShape57 502 none) nineOuterRepairLP57_3 nineOuterRepairMask57 nineOuterRepairMask57OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
