import CardinalityNineOuterRepair127Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP127_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (21, .score 7), (22, .score 8), (900, .known 511), (607, .known 510), (607, .known 509),
  (607, .known 507), (607, .known 503), (607, .known 495), (700, .fixed 415 true)]

def nineOuterRepairCase127_0 : NineOuterCase nineOuterRepairShape127 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP127_0 (lpPass_from_nineFast nineOuterRepairShape127 (shapeKnown 9 nineOuterRepairShape127)
    (outerFixed nineOuterRepairShape127 415 none) nineOuterRepairLP127_0 nineOuterRepairMask127 nineOuterRepairMask127OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP127_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (22, .score 7), (22, .score 8), (900, .known 511), (606, .known 510), (606, .known 509),
  (606, .known 507), (609, .known 503), (609, .known 495), (362, .fixed 487 true)]

def nineOuterRepairCase127_1 : NineOuterCase nineOuterRepairShape127 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP127_1 (lpPass_from_nineFast nineOuterRepairShape127 (shapeKnown 9 nineOuterRepairShape127)
    (outerFixed nineOuterRepairShape127 487 none) nineOuterRepairLP127_1 nineOuterRepairMask127 nineOuterRepairMask127OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
