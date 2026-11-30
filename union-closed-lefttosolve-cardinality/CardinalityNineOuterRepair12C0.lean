import CardinalityNineOuterRepair12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP12_0 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 2), (23, .score 4), (10, .score 5), (22, .score 6),
  (900, .known 511), (800, .known 510), (800, .known 503), (548, .fixed 471 true)]

def nineOuterRepairCase12_0 : NineOuterCase nineOuterRepairShape12 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP12_0 (lpPass_from_nineFast nineOuterRepairShape12 (shapeKnown 9 nineOuterRepairShape12)
    (outerFixed nineOuterRepairShape12 471 none) nineOuterRepairLP12_0 nineOuterRepairMask12 nineOuterRepairMask12OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP12_1 : ShapeLPCombo 9 := [
  (19, .score 1), (19, .score 2), (19, .score 4), (19, .score 5), (26, .score 6),
  (900, .known 511), (800, .known 510), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase12_1 : NineOuterCase nineOuterRepairShape12 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP12_1 (lpPass_from_nineFast nineOuterRepairShape12 (shapeKnown 9 nineOuterRepairShape12)
    (outerFixed nineOuterRepairShape12 502 none) nineOuterRepairLP12_1 nineOuterRepairMask12 nineOuterRepairMask12OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
