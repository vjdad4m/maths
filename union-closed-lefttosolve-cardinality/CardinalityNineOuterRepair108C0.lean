import CardinalityNineOuterRepair108Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP108_0 : ShapeLPCombo 9 := [
  (6, .score 0), (3, .score 1), (6, .score 2), (40, .score 4), (45, .score 8),
  (900, .known 511), (701, .known 510), (757, .known 509), (701, .known 507), (800, .known 503),
  (95, .fixed 487 true)]

def nineOuterRepairCase108_0 : NineOuterCase nineOuterRepairShape108 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP108_0 (lpPass_from_nineFast nineOuterRepairShape108 (shapeKnown 9 nineOuterRepairShape108)
    (outerFixed nineOuterRepairShape108 487 none) nineOuterRepairLP108_0 nineOuterRepairMask108 nineOuterRepairMask108OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP108_1 : ShapeLPCombo 9 := [
  (2, .score 0), (2, .score 1), (44, .score 4), (52, .score 8), (900, .known 511),
  (771, .known 510), (771, .known 509), (800, .known 507), (800, .known 503), (700, .fixed 499 true)]

def nineOuterRepairCase108_1 : NineOuterCase nineOuterRepairShape108 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP108_1 (lpPass_from_nineFast nineOuterRepairShape108 (shapeKnown 9 nineOuterRepairShape108)
    (outerFixed nineOuterRepairShape108 499 none) nineOuterRepairLP108_1 nineOuterRepairMask108 nineOuterRepairMask108OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP108_2 : ShapeLPCombo 9 := [
  (46, .score 4), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (800, .known 503), (700, .fixed 505 true)]

def nineOuterRepairCase108_2 : NineOuterCase nineOuterRepairShape108 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP108_2 (lpPass_from_nineFast nineOuterRepairShape108 (shapeKnown 9 nineOuterRepairShape108)
    (outerFixed nineOuterRepairShape108 505 none) nineOuterRepairLP108_2 nineOuterRepairMask108 nineOuterRepairMask108OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
