import CardinalityNineOuterRepair63Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP63_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (21, .score 3), (21, .score 4), (24, .score 5),
  (13, .score 7), (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507),
  (503, .fixed 127 true)]

def nineOuterRepairCase63_0 : NineOuterCase nineOuterRepairShape63 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP63_0 (lpPass_from_nineFast nineOuterRepairShape63 (shapeKnown 9 nineOuterRepairShape63)
    (outerFixed nineOuterRepairShape63 127 none) nineOuterRepairLP63_0 nineOuterRepairMask63 nineOuterRepairMask63OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP63_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (23, .score 3), (12, .score 4), (22, .score 5),
  (22, .score 7), (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507),
  (518, .fixed 491 true)]

def nineOuterRepairCase63_1 : NineOuterCase nineOuterRepairShape63 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP63_1 (lpPass_from_nineFast nineOuterRepairShape63 (shapeKnown 9 nineOuterRepairShape63)
    (outerFixed nineOuterRepairShape63 491 none) nineOuterRepairLP63_1 nineOuterRepairMask63 nineOuterRepairMask63OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP63_2 : ShapeLPCombo 9 := [
  (9, .score 0), (23, .score 3), (23, .score 4), (22, .score 5), (22, .score 7),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase63_2 : NineOuterCase nineOuterRepairShape63 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP63_2 (lpPass_from_nineFast nineOuterRepairShape63 (shapeKnown 9 nineOuterRepairShape63)
    (outerFixed nineOuterRepairShape63 505 none) nineOuterRepairLP63_2 nineOuterRepairMask63 nineOuterRepairMask63OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP63_3 : ShapeLPCombo 9 := [
  (9, .score 0), (23, .score 3), (23, .score 4), (22, .score 5), (22, .score 7),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 507), (564, .fixed 508 true)]

def nineOuterRepairCase63_3 : NineOuterCase nineOuterRepairShape63 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP63_3 (lpPass_from_nineFast nineOuterRepairShape63 (shapeKnown 9 nineOuterRepairShape63)
    (outerFixed nineOuterRepairShape63 508 none) nineOuterRepairLP63_3 nineOuterRepairMask63 nineOuterRepairMask63OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
