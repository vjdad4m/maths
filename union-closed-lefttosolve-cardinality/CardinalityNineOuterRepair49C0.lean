import CardinalityNineOuterRepair49Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP49_0 : ShapeLPCombo 9 := [
  (36, .score 2), (21, .score 6), (21, .score 7), (21, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (164, .fixed 505 true)]

def nineOuterRepairCase49_0 : NineOuterCase nineOuterRepairShape49 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP49_0 (lpPass_from_nineFast nineOuterRepairShape49 (shapeKnown 9 nineOuterRepairShape49)
    (outerFixed nineOuterRepairShape49 505 none) nineOuterRepairLP49_0 nineOuterRepairMask49 nineOuterRepairMask49OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP49_1 : ShapeLPCombo 9 := [
  (36, .score 2), (21, .score 6), (21, .score 7), (21, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase49_1 : NineOuterCase nineOuterRepairShape49 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP49_1 (lpPass_from_nineFast nineOuterRepairShape49 (shapeKnown 9 nineOuterRepairShape49)
    (outerFixed nineOuterRepairShape49 508 none) nineOuterRepairLP49_1 nineOuterRepairMask49 nineOuterRepairMask49OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
