import CardinalityNineOuterRepair32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP32_0 : ShapeLPCombo 9 := [
  (8, .score 0), (8, .score 1), (29, .score 2), (18, .score 6), (18, .score 7),
  (18, .score 8), (900, .known 511), (663, .known 510), (663, .known 509), (700, .fixed 463 true)]

def nineOuterRepairCase32_0 : NineOuterCase nineOuterRepairShape32 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP32_0 (lpPass_from_nineFast nineOuterRepairShape32 (shapeKnown 9 nineOuterRepairShape32)
    (outerFixed nineOuterRepairShape32 463 none) nineOuterRepairLP32_0 nineOuterRepairMask32 nineOuterRepairMask32OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP32_1 : ShapeLPCombo 9 := [
  (11, .score 0), (8, .score 1), (26, .score 2), (18, .score 6), (18, .score 7),
  (18, .score 8), (900, .known 511), (611, .known 510), (663, .known 509), (306, .fixed 499 true)]

def nineOuterRepairCase32_1 : NineOuterCase nineOuterRepairShape32 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP32_1 (lpPass_from_nineFast nineOuterRepairShape32 (shapeKnown 9 nineOuterRepairShape32)
    (outerFixed nineOuterRepairShape32 499 none) nineOuterRepairLP32_1 nineOuterRepairMask32 nineOuterRepairMask32OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP32_2 : ShapeLPCombo 9 := [
  (33, .score 2), (22, .score 6), (22, .score 7), (22, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase32_2 : NineOuterCase nineOuterRepairShape32 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP32_2 (lpPass_from_nineFast nineOuterRepairShape32 (shapeKnown 9 nineOuterRepairShape32)
    (outerFixed nineOuterRepairShape32 508 none) nineOuterRepairLP32_2 nineOuterRepairMask32 nineOuterRepairMask32OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
