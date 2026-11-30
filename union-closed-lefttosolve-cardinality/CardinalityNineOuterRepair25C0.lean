import CardinalityNineOuterRepair25Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP25_0 : ShapeLPCombo 9 := [
  (10, .score 2), (36, .score 3), (9, .score 4), (44, .score 5), (900, .known 511),
  (800, .known 510), (800, .known 509), (559, .fixed 493 true)]

def nineOuterRepairCase25_0 : NineOuterCase nineOuterRepairShape25 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP25_0 (lpPass_from_nineFast nineOuterRepairShape25 (shapeKnown 9 nineOuterRepairShape25)
    (outerFixed nineOuterRepairShape25 493 none) nineOuterRepairLP25_0 nineOuterRepairMask25 nineOuterRepairMask25OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP25_1 : ShapeLPCombo 9 := [
  (12, .score 2), (34, .score 3), (12, .score 4), (43, .score 5), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase25_1 : NineOuterCase nineOuterRepairShape25 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP25_1 (lpPass_from_nineFast nineOuterRepairShape25 (shapeKnown 9 nineOuterRepairShape25)
    (outerFixed nineOuterRepairShape25 508 none) nineOuterRepairLP25_1 nineOuterRepairMask25 nineOuterRepairMask25OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
