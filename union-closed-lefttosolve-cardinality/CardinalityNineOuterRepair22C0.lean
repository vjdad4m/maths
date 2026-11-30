import CardinalityNineOuterRepair22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP22_0 : ShapeLPCombo 9 := [
  (6, .score 0), (17, .score 2), (17, .score 3), (17, .score 4), (22, .score 5),
  (22, .score 7), (900, .known 511), (706, .known 510), (800, .known 509), (367, .fixed 127 true)]

def nineOuterRepairCase22_0 : NineOuterCase nineOuterRepairShape22 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP22_0 (lpPass_from_nineFast nineOuterRepairShape22 (shapeKnown 9 nineOuterRepairShape22)
    (outerFixed nineOuterRepairShape22 127 none) nineOuterRepairLP22_0 nineOuterRepairMask22 nineOuterRepairMask22OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP22_1 : ShapeLPCombo 9 := [
  (9, .score 0), (20, .score 2), (13, .score 3), (13, .score 4), (23, .score 5),
  (23, .score 7), (900, .known 511), (645, .known 510), (800, .known 509), (511, .fixed 493 true)]

def nineOuterRepairCase22_1 : NineOuterCase nineOuterRepairShape22 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP22_1 (lpPass_from_nineFast nineOuterRepairShape22 (shapeKnown 9 nineOuterRepairShape22)
    (outerFixed nineOuterRepairShape22 493 none) nineOuterRepairLP22_1 nineOuterRepairMask22 nineOuterRepairMask22OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP22_2 : ShapeLPCombo 9 := [
  (5, .score 0), (16, .score 2), (16, .score 3), (16, .score 4), (23, .score 5),
  (23, .score 7), (900, .known 511), (710, .known 510), (800, .known 509), (620, .fixed 508 true)]

def nineOuterRepairCase22_2 : NineOuterCase nineOuterRepairShape22 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP22_2 (lpPass_from_nineFast nineOuterRepairShape22 (shapeKnown 9 nineOuterRepairShape22)
    (outerFixed nineOuterRepairShape22 508 none) nineOuterRepairLP22_2 nineOuterRepairMask22 nineOuterRepairMask22OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
