import CardinalityNineOuterRepair41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP41_0 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (29, .score 6), (900, .known 511), (628, .known 510), (800, .known 509), (473, .fixed 477 true)]

def nineOuterRepairCase41_0 : NineOuterCase nineOuterRepairShape41 where
  d := 477
  a := none
  proof := .leaf nineOuterRepairLP41_0 (lpPass_from_nineFast nineOuterRepairShape41 (shapeKnown 9 nineOuterRepairShape41)
    (outerFixed nineOuterRepairShape41 477 none) nineOuterRepairLP41_0 nineOuterRepairMask41 nineOuterRepairMask41OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP41_1 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (29, .score 6), (900, .known 511), (628, .known 510), (800, .known 509), (548, .fixed 508 true)]

def nineOuterRepairCase41_1 : NineOuterCase nineOuterRepairShape41 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP41_1 (lpPass_from_nineFast nineOuterRepairShape41 (shapeKnown 9 nineOuterRepairShape41)
    (outerFixed nineOuterRepairShape41 508 none) nineOuterRepairLP41_1 nineOuterRepairMask41 nineOuterRepairMask41OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
