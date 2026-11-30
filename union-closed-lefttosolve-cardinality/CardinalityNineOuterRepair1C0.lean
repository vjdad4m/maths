import CardinalityNineOuterRepair1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP1_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (21, .score 2), (25, .score 4), (36, .score 8),
  (900, .known 511), (645, .known 510), (645, .known 509), (700, .fixed 319 true)]

def nineOuterRepairCase1_0 : NineOuterCase nineOuterRepairShape1 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP1_0 (lpPass_from_nineFast nineOuterRepairShape1 (shapeKnown 9 nineOuterRepairShape1)
    (outerFixed nineOuterRepairShape1 319 none) nineOuterRepairLP1_0 nineOuterRepairMask1 nineOuterRepairMask1OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP1_1 : ShapeLPCombo 9 := [
  (1, .score 0), (1, .score 1), (43, .score 2), (8, .score 4), (46, .score 8),
  (900, .known 511), (783, .known 510), (783, .known 509), (574, .fixed 463 true)]

def nineOuterRepairCase1_1 : NineOuterCase nineOuterRepairShape1 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP1_1 (lpPass_from_nineFast nineOuterRepairShape1 (shapeKnown 9 nineOuterRepairShape1)
    (outerFixed nineOuterRepairShape1 463 none) nineOuterRepairLP1_1 nineOuterRepairMask1 nineOuterRepairMask1OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP1_2 : ShapeLPCombo 9 := [
  (12, .score 2), (43, .score 4), (45, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase1_2 : NineOuterCase nineOuterRepairShape1 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP1_2 (lpPass_from_nineFast nineOuterRepairShape1 (shapeKnown 9 nineOuterRepairShape1)
    (outerFixed nineOuterRepairShape1 508 none) nineOuterRepairLP1_2 nineOuterRepairMask1 nineOuterRepairMask1OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
