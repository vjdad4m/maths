import CardinalityNineOuterRepair20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP20_0 : ShapeLPCombo 9 := [
  (44, .score 2), (10, .score 3), (45, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (548, .fixed 487 true)]

def nineOuterRepairCase20_0 : NineOuterCase nineOuterRepairShape20 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP20_0 (lpPass_from_nineFast nineOuterRepairShape20 (shapeKnown 9 nineOuterRepairShape20)
    (outerFixed nineOuterRepairShape20 487 none) nineOuterRepairLP20_0 nineOuterRepairMask20 nineOuterRepairMask20OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP20_1 : ShapeLPCombo 9 := [
  (10, .score 2), (44, .score 3), (45, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (548, .fixed 505 true)]

def nineOuterRepairCase20_1 : NineOuterCase nineOuterRepairShape20 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP20_1 (lpPass_from_nineFast nineOuterRepairShape20 (shapeKnown 9 nineOuterRepairShape20)
    (outerFixed nineOuterRepairShape20 505 none) nineOuterRepairLP20_1 nineOuterRepairMask20 nineOuterRepairMask20OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP20_2 : ShapeLPCombo 9 := [
  (43, .score 2), (13, .score 3), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase20_2 : NineOuterCase nineOuterRepairShape20 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP20_2 (lpPass_from_nineFast nineOuterRepairShape20 (shapeKnown 9 nineOuterRepairShape20)
    (outerFixed nineOuterRepairShape20 508 none) nineOuterRepairLP20_2 nineOuterRepairMask20 nineOuterRepairMask20OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
