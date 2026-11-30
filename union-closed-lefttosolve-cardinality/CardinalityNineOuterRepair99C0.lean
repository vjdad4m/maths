import CardinalityNineOuterRepair99Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP99_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (23, .score 4),
  (32, .score 6), (900, .known 511), (607, .known 510), (607, .known 509), (607, .known 507),
  (607, .known 503), (359, .fixed 463 true)]

def nineOuterRepairCase99_0 : NineOuterCase nineOuterRepairShape99 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP99_0 (lpPass_from_nineFast nineOuterRepairShape99 (shapeKnown 9 nineOuterRepairShape99)
    (outerFixed nineOuterRepairShape99 463 none) nineOuterRepairLP99_0 nineOuterRepairMask99 nineOuterRepairMask99OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP99_1 : ShapeLPCombo 9 := [
  (6, .score 0), (6, .score 1), (3, .score 2), (3, .score 3), (40, .score 4),
  (43, .score 6), (900, .known 511), (701, .known 510), (701, .known 509), (756, .known 507),
  (756, .known 503), (623, .fixed 499 true)]

def nineOuterRepairCase99_1 : NineOuterCase nineOuterRepairShape99 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP99_1 (lpPass_from_nineFast nineOuterRepairShape99 (shapeKnown 9 nineOuterRepairShape99)
    (outerFixed nineOuterRepairShape99 499 none) nineOuterRepairLP99_1 nineOuterRepairMask99 nineOuterRepairMask99OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
