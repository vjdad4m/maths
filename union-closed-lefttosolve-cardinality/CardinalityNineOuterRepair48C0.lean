import CardinalityNineOuterRepair48Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP48_0 : ShapeLPCombo 9 := [
  (13, .score 0), (30, .score 2), (14, .score 5), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (584, .known 510), (800, .known 509), (700, .fixed 487 true)]

def nineOuterRepairCase48_0 : NineOuterCase nineOuterRepairShape48 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP48_0 (lpPass_from_nineFast nineOuterRepairShape48 (shapeKnown 9 nineOuterRepairShape48)
    (outerFixed nineOuterRepairShape48 487 none) nineOuterRepairLP48_0 nineOuterRepairMask48 nineOuterRepairMask48OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP48_1 : ShapeLPCombo 9 := [
  (13, .score 0), (28, .score 2), (15, .score 5), (15, .score 6), (15, .score 7),
  (15, .score 8), (900, .known 511), (575, .known 510), (800, .known 509), (287, .fixed 505 true)]

def nineOuterRepairCase48_1 : NineOuterCase nineOuterRepairShape48 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP48_1 (lpPass_from_nineFast nineOuterRepairShape48 (shapeKnown 9 nineOuterRepairShape48)
    (outerFixed nineOuterRepairShape48 505 none) nineOuterRepairLP48_1 nineOuterRepairMask48 nineOuterRepairMask48OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP48_2 : ShapeLPCombo 9 := [
  (11, .score 0), (30, .score 2), (15, .score 5), (15, .score 6), (15, .score 7),
  (15, .score 8), (900, .known 511), (611, .known 510), (800, .known 509), (533, .fixed 508 true)]

def nineOuterRepairCase48_2 : NineOuterCase nineOuterRepairShape48 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP48_2 (lpPass_from_nineFast nineOuterRepairShape48 (shapeKnown 9 nineOuterRepairShape48)
    (outerFixed nineOuterRepairShape48 508 none) nineOuterRepairLP48_2 nineOuterRepairMask48 nineOuterRepairMask48OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
