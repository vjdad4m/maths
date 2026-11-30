import CardinalityNineOuterRepair24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP24_0 : ShapeLPCombo 9 := [
  (33, .score 2), (13, .score 3), (10, .score 4), (44, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (548, .fixed 493 true)]

def nineOuterRepairCase24_0 : NineOuterCase nineOuterRepairShape24 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP24_0 (lpPass_from_nineFast nineOuterRepairShape24 (shapeKnown 9 nineOuterRepairShape24)
    (outerFixed nineOuterRepairShape24 493 none) nineOuterRepairLP24_0 nineOuterRepairMask24 nineOuterRepairMask24OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP24_1 : ShapeLPCombo 9 := [
  (29, .score 2), (14, .score 3), (14, .score 4), (43, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase24_1 : NineOuterCase nineOuterRepairShape24 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP24_1 (lpPass_from_nineFast nineOuterRepairShape24 (shapeKnown 9 nineOuterRepairShape24)
    (outerFixed nineOuterRepairShape24 508 none) nineOuterRepairLP24_1 nineOuterRepairMask24 nineOuterRepairMask24OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
