import CardinalityNineOuterRepair56Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP56_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (23, .score 3), (23, .score 5),
  (20, .score 7), (900, .known 511), (607, .known 510), (607, .known 509), (607, .known 507),
  (393, .fixed 127 true)]

def nineOuterRepairCase56_0 : NineOuterCase nineOuterRepairShape56 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP56_0 (lpPass_from_nineFast nineOuterRepairShape56 (shapeKnown 9 nineOuterRepairShape56)
    (outerFixed nineOuterRepairShape56 127 none) nineOuterRepairLP56_0 nineOuterRepairMask56 nineOuterRepairMask56OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP56_1 : ShapeLPCombo 9 := [
  (14, .score 0), (9, .score 1), (9, .score 2), (23, .score 3), (23, .score 5),
  (23, .score 7), (900, .known 511), (568, .known 510), (645, .known 509), (645, .known 507),
  (427, .fixed 505 true)]

def nineOuterRepairCase56_1 : NineOuterCase nineOuterRepairShape56 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP56_1 (lpPass_from_nineFast nineOuterRepairShape56 (shapeKnown 9 nineOuterRepairShape56)
    (outerFixed nineOuterRepairShape56 505 none) nineOuterRepairLP56_1 nineOuterRepairMask56 nineOuterRepairMask56OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
