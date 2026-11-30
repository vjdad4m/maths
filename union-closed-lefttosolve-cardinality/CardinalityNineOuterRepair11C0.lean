import CardinalityNineOuterRepair11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP11_0 : ShapeLPCombo 9 := [
  (19, .score 1), (19, .score 2), (19, .score 4), (19, .score 5), (26, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 503), (700, .fixed 319 true)]

def nineOuterRepairCase11_0 : NineOuterCase nineOuterRepairShape11 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP11_0 (lpPass_from_nineFast nineOuterRepairShape11 (shapeKnown 9 nineOuterRepairShape11)
    (outerFixed nineOuterRepairShape11 319 none) nineOuterRepairLP11_0 nineOuterRepairMask11 nineOuterRepairMask11OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP11_1 : ShapeLPCombo 9 := [
  (21, .score 1), (21, .score 2), (21, .score 4), (13, .score 5), (23, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 503), (510, .fixed 471 true)]

def nineOuterRepairCase11_1 : NineOuterCase nineOuterRepairShape11 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP11_1 (lpPass_from_nineFast nineOuterRepairShape11 (shapeKnown 9 nineOuterRepairShape11)
    (outerFixed nineOuterRepairShape11 471 none) nineOuterRepairLP11_1 nineOuterRepairMask11 nineOuterRepairMask11OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP11_2 : ShapeLPCombo 9 := [
  (19, .score 1), (19, .score 2), (19, .score 4), (19, .score 5), (6, .score 6),
  (20, .score 8), (900, .known 511), (800, .known 510), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase11_2 : NineOuterCase nineOuterRepairShape11 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP11_2 (lpPass_from_nineFast nineOuterRepairShape11 (shapeKnown 9 nineOuterRepairShape11)
    (outerFixed nineOuterRepairShape11 502 none) nineOuterRepairLP11_2 nineOuterRepairMask11 nineOuterRepairMask11OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
