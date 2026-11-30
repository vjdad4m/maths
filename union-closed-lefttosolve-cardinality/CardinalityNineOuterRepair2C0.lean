import CardinalityNineOuterRepair2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP2_0 : ShapeLPCombo 9 := [
  (46, .score 2), (8, .score 4), (45, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (574, .fixed 463 true)]

def nineOuterRepairCase2_0 : NineOuterCase nineOuterRepairShape2 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP2_0 (lpPass_from_nineFast nineOuterRepairShape2 (shapeKnown 9 nineOuterRepairShape2)
    (outerFixed nineOuterRepairShape2 463 none) nineOuterRepairLP2_0 nineOuterRepairMask2 nineOuterRepairMask2OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP2_1 : ShapeLPCombo 9 := [
  (45, .score 2), (9, .score 4), (45, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase2_1 : NineOuterCase nineOuterRepairShape2 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP2_1 (lpPass_from_nineFast nineOuterRepairShape2 (shapeKnown 9 nineOuterRepairShape2)
    (outerFixed nineOuterRepairShape2 508 none) nineOuterRepairLP2_1 nineOuterRepairMask2 nineOuterRepairMask2OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
