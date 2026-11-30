import CardinalityNineOuterRepair71Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP71_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (22, .score 3), (23, .score 7),
  (23, .score 8), (900, .known 511), (615, .known 510), (615, .known 509), (615, .known 507),
  (700, .fixed 415 true)]

def nineOuterRepairCase71_0 : NineOuterCase nineOuterRepairShape71 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP71_0 (lpPass_from_nineFast nineOuterRepairShape71 (shapeKnown 9 nineOuterRepairShape71)
    (outerFixed nineOuterRepairShape71 415 none) nineOuterRepairLP71_0 nineOuterRepairMask71 nineOuterRepairMask71OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP71_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (22, .score 3), (23, .score 7),
  (23, .score 8), (900, .known 511), (615, .known 510), (615, .known 509), (615, .known 507),
  (370, .fixed 487 true)]

def nineOuterRepairCase71_1 : NineOuterCase nineOuterRepairShape71 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP71_1 (lpPass_from_nineFast nineOuterRepairShape71 (shapeKnown 9 nineOuterRepairShape71)
    (outerFixed nineOuterRepairShape71 487 none) nineOuterRepairLP71_1 nineOuterRepairMask71 nineOuterRepairMask71OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP71_2 : ShapeLPCombo 9 := [
  (14, .score 0), (1, .score 1), (1, .score 2), (30, .score 3), (27, .score 7),
  (27, .score 8), (900, .known 511), (561, .known 510), (783, .known 509), (783, .known 507),
  (670, .fixed 505 true)]

def nineOuterRepairCase71_2 : NineOuterCase nineOuterRepairShape71 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP71_2 (lpPass_from_nineFast nineOuterRepairShape71 (shapeKnown 9 nineOuterRepairShape71)
    (outerFixed nineOuterRepairShape71 505 none) nineOuterRepairLP71_2 nineOuterRepairMask71 nineOuterRepairMask71OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
