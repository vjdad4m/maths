import CardinalityNineOuterRepair40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP40_0 : ShapeLPCombo 9 := [
  (13, .score 0), (14, .score 2), (14, .score 3), (14, .score 4), (14, .score 5),
  (30, .score 8), (900, .known 511), (584, .known 510), (800, .known 509), (700, .fixed 319 true)]

def nineOuterRepairCase40_0 : NineOuterCase nineOuterRepairShape40 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP40_0 (lpPass_from_nineFast nineOuterRepairShape40 (shapeKnown 9 nineOuterRepairShape40)
    (outerFixed nineOuterRepairShape40 319 none) nineOuterRepairLP40_0 nineOuterRepairMask40 nineOuterRepairMask40OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP40_1 : ShapeLPCombo 9 := [
  (13, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (13, .score 5),
  (29, .score 8), (900, .known 511), (584, .known 510), (800, .known 509), (510, .fixed 477 true)]

def nineOuterRepairCase40_1 : NineOuterCase nineOuterRepairShape40 where
  d := 477
  a := none
  proof := .leaf nineOuterRepairLP40_1 (lpPass_from_nineFast nineOuterRepairShape40 (shapeKnown 9 nineOuterRepairShape40)
    (outerFixed nineOuterRepairShape40 477 none) nineOuterRepairLP40_1 nineOuterRepairMask40 nineOuterRepairMask40OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP40_2 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (29, .score 8), (900, .known 511), (628, .known 510), (800, .known 509), (548, .fixed 508 true)]

def nineOuterRepairCase40_2 : NineOuterCase nineOuterRepairShape40 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP40_2 (lpPass_from_nineFast nineOuterRepairShape40 (shapeKnown 9 nineOuterRepairShape40)
    (outerFixed nineOuterRepairShape40 508 none) nineOuterRepairLP40_2 nineOuterRepairMask40 nineOuterRepairMask40OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
