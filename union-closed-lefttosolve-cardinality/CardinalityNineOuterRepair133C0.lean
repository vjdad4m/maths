import CardinalityNineOuterRepair133Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP133_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (23, .score 4), (23, .score 6),
  (22, .score 8), (900, .known 511), (620, .known 510), (620, .known 509), (620, .known 507),
  (800, .known 503), (800, .known 479), (800, .known 383), (375, .fixed 127 true)]

def nineOuterRepairCase133_0 : NineOuterCase nineOuterRepairShape133 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP133_0 (lpPass_from_nineFast nineOuterRepairShape133 (shapeKnown 9 nineOuterRepairShape133)
    (outerFixed nineOuterRepairShape133 127 none) nineOuterRepairLP133_0 nineOuterRepairMask133 nineOuterRepairMask133OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP133_1 : ShapeLPCombo 9 := [
  (12, .score 0), (10, .score 1), (10, .score 2), (23, .score 4), (23, .score 6),
  (23, .score 8), (900, .known 511), (603, .known 510), (628, .known 509), (628, .known 507),
  (800, .known 503), (800, .known 479), (800, .known 383), (700, .fixed 351 true)]

def nineOuterRepairCase133_1 : NineOuterCase nineOuterRepairShape133 where
  d := 351
  a := none
  proof := .leaf nineOuterRepairLP133_1 (lpPass_from_nineFast nineOuterRepairShape133 (shapeKnown 9 nineOuterRepairShape133)
    (outerFixed nineOuterRepairShape133 351 none) nineOuterRepairLP133_1 nineOuterRepairMask133 nineOuterRepairMask133OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP133_2 : ShapeLPCombo 9 := [
  (10, .score 0), (12, .score 1), (10, .score 2), (23, .score 4), (23, .score 6),
  (23, .score 8), (900, .known 511), (628, .known 510), (603, .known 509), (628, .known 507),
  (800, .known 503), (800, .known 479), (800, .known 383), (548, .fixed 379 true)]

def nineOuterRepairCase133_2 : NineOuterCase nineOuterRepairShape133 where
  d := 379
  a := none
  proof := .leaf nineOuterRepairLP133_2 (lpPass_from_nineFast nineOuterRepairShape133 (shapeKnown 9 nineOuterRepairShape133)
    (outerFixed nineOuterRepairShape133 379 none) nineOuterRepairLP133_2 nineOuterRepairMask133 nineOuterRepairMask133OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP133_3 : ShapeLPCombo 9 := [
  (12, .score 0), (10, .score 1), (10, .score 2), (23, .score 4), (23, .score 6),
  (23, .score 8), (900, .known 511), (602, .known 510), (629, .known 509), (629, .known 507),
  (800, .known 503), (800, .known 479), (800, .known 383), (398, .fixed 505 true)]

def nineOuterRepairCase133_3 : NineOuterCase nineOuterRepairShape133 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP133_3 (lpPass_from_nineFast nineOuterRepairShape133 (shapeKnown 9 nineOuterRepairShape133)
    (outerFixed nineOuterRepairShape133 505 none) nineOuterRepairLP133_3 nineOuterRepairMask133 nineOuterRepairMask133OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
