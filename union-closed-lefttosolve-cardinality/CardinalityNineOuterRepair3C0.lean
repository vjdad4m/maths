import CardinalityNineOuterRepair3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP3_0 : ShapeLPCombo 9 := [
  (14, .score 2), (43, .score 5), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 319 true)]

def nineOuterRepairCase3_0 : NineOuterCase nineOuterRepairShape3 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP3_0 (lpPass_from_nineFast nineOuterRepairShape3 (shapeKnown 9 nineOuterRepairShape3)
    (outerFixed nineOuterRepairShape3 319 none) nineOuterRepairLP3_0 nineOuterRepairMask3 nineOuterRepairMask3OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP3_1 : ShapeLPCombo 9 := [
  (11, .score 2), (44, .score 5), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (533, .fixed 505 true)]

def nineOuterRepairCase3_1 : NineOuterCase nineOuterRepairShape3 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP3_1 (lpPass_from_nineFast nineOuterRepairShape3 (shapeKnown 9 nineOuterRepairShape3)
    (outerFixed nineOuterRepairShape3 505 none) nineOuterRepairLP3_1 nineOuterRepairMask3 nineOuterRepairMask3OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP3_2 : ShapeLPCombo 9 := [
  (14, .score 2), (43, .score 5), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase3_2 : NineOuterCase nineOuterRepairShape3 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP3_2 (lpPass_from_nineFast nineOuterRepairShape3 (shapeKnown 9 nineOuterRepairShape3)
    (outerFixed nineOuterRepairShape3 508 none) nineOuterRepairLP3_2 nineOuterRepairMask3 nineOuterRepairMask3OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
