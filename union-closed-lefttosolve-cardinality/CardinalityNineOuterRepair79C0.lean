import CardinalityNineOuterRepair79Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP79_0 : ShapeLPCombo 9 := [
  (11, .score 0), (28, .score 2), (28, .score 4), (17, .score 7), (17, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 415 true)]

def nineOuterRepairCase79_0 : NineOuterCase nineOuterRepairShape79 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP79_0 (lpPass_from_nineFast nineOuterRepairShape79 (shapeKnown 9 nineOuterRepairShape79)
    (outerFixed nineOuterRepairShape79 415 none) nineOuterRepairLP79_0 nineOuterRepairMask79 nineOuterRepairMask79OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP79_1 : ShapeLPCombo 9 := [
  (12, .score 0), (23, .score 2), (22, .score 4), (21, .score 7), (21, .score 8),
  (900, .known 511), (601, .known 510), (800, .known 509), (800, .known 503), (363, .fixed 487 true)]

def nineOuterRepairCase79_1 : NineOuterCase nineOuterRepairShape79 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP79_1 (lpPass_from_nineFast nineOuterRepairShape79 (shapeKnown 9 nineOuterRepairShape79)
    (outerFixed nineOuterRepairShape79 487 none) nineOuterRepairLP79_1 nineOuterRepairMask79 nineOuterRepairMask79OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP79_2 : ShapeLPCombo 9 := [
  (11, .score 0), (28, .score 2), (28, .score 4), (17, .score 7), (17, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase79_2 : NineOuterCase nineOuterRepairShape79 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP79_2 (lpPass_from_nineFast nineOuterRepairShape79 (shapeKnown 9 nineOuterRepairShape79)
    (outerFixed nineOuterRepairShape79 501 none) nineOuterRepairLP79_2 nineOuterRepairMask79 nineOuterRepairMask79OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP79_3 : ShapeLPCombo 9 := [
  (34, .score 2), (23, .score 4), (21, .score 7), (21, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase79_3 : NineOuterCase nineOuterRepairShape79 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP79_3 (lpPass_from_nineFast nineOuterRepairShape79 (shapeKnown 9 nineOuterRepairShape79)
    (outerFixed nineOuterRepairShape79 502 none) nineOuterRepairLP79_3 nineOuterRepairMask79 nineOuterRepairMask79OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
