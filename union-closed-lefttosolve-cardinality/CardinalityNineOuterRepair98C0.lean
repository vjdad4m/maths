import CardinalityNineOuterRepair98Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP98_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (27, .score 4),
  (36, .score 8), (900, .known 511), (645, .known 510), (645, .known 509), (645, .known 507),
  (645, .known 503), (700, .fixed 319 true)]

def nineOuterRepairCase98_0 : NineOuterCase nineOuterRepairShape98 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP98_0 (lpPass_from_nineFast nineOuterRepairShape98 (shapeKnown 9 nineOuterRepairShape98)
    (outerFixed nineOuterRepairShape98 319 none) nineOuterRepairLP98_0 nineOuterRepairMask98 nineOuterRepairMask98OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP98_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (22, .score 4),
  (35, .score 8), (900, .known 511), (618, .known 510), (618, .known 509), (618, .known 507),
  (618, .known 503), (364, .fixed 463 true)]

def nineOuterRepairCase98_1 : NineOuterCase nineOuterRepairShape98 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP98_1 (lpPass_from_nineFast nineOuterRepairShape98 (shapeKnown 9 nineOuterRepairShape98)
    (outerFixed nineOuterRepairShape98 463 none) nineOuterRepairLP98_1 nineOuterRepairMask98 nineOuterRepairMask98OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP98_2 : ShapeLPCombo 9 := [
  (5, .score 0), (5, .score 1), (3, .score 2), (3, .score 3), (37, .score 4),
  (46, .score 8), (900, .known 511), (707, .known 510), (707, .known 509), (751, .known 507),
  (751, .known 503), (613, .fixed 499 true)]

def nineOuterRepairCase98_2 : NineOuterCase nineOuterRepairShape98 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP98_2 (lpPass_from_nineFast nineOuterRepairShape98 (shapeKnown 9 nineOuterRepairShape98)
    (outerFixed nineOuterRepairShape98 499 none) nineOuterRepairLP98_2 nineOuterRepairMask98 nineOuterRepairMask98OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
