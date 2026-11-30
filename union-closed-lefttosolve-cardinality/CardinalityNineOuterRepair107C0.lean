import CardinalityNineOuterRepair107Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP107_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (25, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (623, .known 510), (623, .known 509), (623, .known 507),
  (800, .known 503), (700, .fixed 415 true)]

def nineOuterRepairCase107_0 : NineOuterCase nineOuterRepairShape107 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP107_0 (lpPass_from_nineFast nineOuterRepairShape107 (shapeKnown 9 nineOuterRepairShape107)
    (outerFixed nineOuterRepairShape107 415 none) nineOuterRepairLP107_0 nineOuterRepairMask107 nineOuterRepairMask107OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP107_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (25, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (623, .known 510), (623, .known 509), (623, .known 507),
  (800, .known 503), (330, .fixed 487 true)]

def nineOuterRepairCase107_1 : NineOuterCase nineOuterRepairShape107 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP107_1 (lpPass_from_nineFast nineOuterRepairShape107 (shapeKnown 9 nineOuterRepairShape107)
    (outerFixed nineOuterRepairShape107 487 none) nineOuterRepairLP107_1 nineOuterRepairMask107 nineOuterRepairMask107OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP107_2 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (1, .score 2), (34, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (623, .known 510), (623, .known 509), (783, .known 507),
  (800, .known 503), (685, .fixed 499 true)]

def nineOuterRepairCase107_2 : NineOuterCase nineOuterRepairShape107 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP107_2 (lpPass_from_nineFast nineOuterRepairShape107 (shapeKnown 9 nineOuterRepairShape107)
    (outerFixed nineOuterRepairShape107 499 none) nineOuterRepairLP107_2 nineOuterRepairMask107 nineOuterRepairMask107OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP107_3 : ShapeLPCombo 9 := [
  (10, .score 0), (1, .score 1), (9, .score 2), (34, .score 4), (23, .score 7),
  (23, .score 8), (900, .known 511), (630, .known 510), (783, .known 509), (645, .known 507),
  (800, .known 503), (548, .fixed 505 true)]

def nineOuterRepairCase107_3 : NineOuterCase nineOuterRepairShape107 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP107_3 (lpPass_from_nineFast nineOuterRepairShape107 (shapeKnown 9 nineOuterRepairShape107)
    (outerFixed nineOuterRepairShape107 505 none) nineOuterRepairLP107_3 nineOuterRepairMask107 nineOuterRepairMask107OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
