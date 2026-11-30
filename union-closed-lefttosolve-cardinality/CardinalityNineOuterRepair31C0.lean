import CardinalityNineOuterRepair31Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP31_0 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 2), (11, .score 4), (11, .score 5), (11, .score 6),
  (22, .score 7), (900, .known 511), (800, .known 510), (800, .known 503), (367, .fixed 127 true)]

def nineOuterRepairCase31_0 : NineOuterCase nineOuterRepairShape31 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP31_0 (lpPass_from_nineFast nineOuterRepairShape31 (shapeKnown 9 nineOuterRepairShape31)
    (outerFixed nineOuterRepairShape31 127 none) nineOuterRepairLP31_0 nineOuterRepairMask31 nineOuterRepairMask31OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP31_1 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 2), (11, .score 4), (11, .score 5), (11, .score 6),
  (22, .score 7), (900, .known 511), (800, .known 510), (800, .known 503), (533, .fixed 439 true)]

def nineOuterRepairCase31_1 : NineOuterCase nineOuterRepairShape31 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP31_1 (lpPass_from_nineFast nineOuterRepairShape31 (shapeKnown 9 nineOuterRepairShape31)
    (outerFixed nineOuterRepairShape31 439 none) nineOuterRepairLP31_1 nineOuterRepairMask31 nineOuterRepairMask31OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP31_2 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 2), (11, .score 4), (11, .score 5), (11, .score 6),
  (22, .score 7), (900, .known 511), (800, .known 510), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase31_2 : NineOuterCase nineOuterRepairShape31 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP31_2 (lpPass_from_nineFast nineOuterRepairShape31 (shapeKnown 9 nineOuterRepairShape31)
    (outerFixed nineOuterRepairShape31 502 none) nineOuterRepairLP31_2 nineOuterRepairMask31 nineOuterRepairMask31OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP31_3 : ShapeLPCombo 9 := [
  (15, .score 1), (15, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (26, .score 7), (900, .known 511), (800, .known 510), (800, .known 503), (478, .fixed 506 true)]

def nineOuterRepairCase31_3 : NineOuterCase nineOuterRepairShape31 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP31_3 (lpPass_from_nineFast nineOuterRepairShape31 (shapeKnown 9 nineOuterRepairShape31)
    (outerFixed nineOuterRepairShape31 506 none) nineOuterRepairLP31_3 nineOuterRepairMask31 nineOuterRepairMask31OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
