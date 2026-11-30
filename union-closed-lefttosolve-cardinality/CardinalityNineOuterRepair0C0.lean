import CardinalityNineOuterRepair0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP0_0 : ShapeLPCombo 9 := [
  (33, .score 2), (23, .score 3), (23, .score 5), (22, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (374, .fixed 127 true)]

def nineOuterRepairCase0_0 : NineOuterCase nineOuterRepairShape0 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP0_0 (lpPass_from_nineFast nineOuterRepairShape0 (shapeKnown 9 nineOuterRepairShape0)
    (outerFixed nineOuterRepairShape0 127 none) nineOuterRepairLP0_0 nineOuterRepairMask0 nineOuterRepairMask0OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP0_1 : ShapeLPCombo 9 := [
  (9, .score 0), (23, .score 2), (23, .score 3), (23, .score 5), (23, .score 7),
  (900, .known 511), (645, .known 510), (800, .known 509), (359, .fixed 505 true)]

def nineOuterRepairCase0_1 : NineOuterCase nineOuterRepairShape0 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP0_1 (lpPass_from_nineFast nineOuterRepairShape0 (shapeKnown 9 nineOuterRepairShape0)
    (outerFixed nineOuterRepairShape0 505 none) nineOuterRepairLP0_1 nineOuterRepairMask0 nineOuterRepairMask0OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP0_2 : ShapeLPCombo 9 := [
  (33, .score 2), (22, .score 3), (22, .score 5), (22, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase0_2 : NineOuterCase nineOuterRepairShape0 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP0_2 (lpPass_from_nineFast nineOuterRepairShape0 (shapeKnown 9 nineOuterRepairShape0)
    (outerFixed nineOuterRepairShape0 508 none) nineOuterRepairLP0_2 nineOuterRepairMask0 nineOuterRepairMask0OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
