import CardinalityNineOuterRepair19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP19_0 : ShapeLPCombo 9 := [
  (33, .score 2), (22, .score 3), (22, .score 7), (22, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 415 true)]

def nineOuterRepairCase19_0 : NineOuterCase nineOuterRepairShape19 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP19_0 (lpPass_from_nineFast nineOuterRepairShape19 (shapeKnown 9 nineOuterRepairShape19)
    (outerFixed nineOuterRepairShape19 415 none) nineOuterRepairLP19_0 nineOuterRepairMask19 nineOuterRepairMask19OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP19_1 : ShapeLPCombo 9 := [
  (34, .score 2), (20, .score 3), (23, .score 7), (23, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (398, .fixed 487 true)]

def nineOuterRepairCase19_1 : NineOuterCase nineOuterRepairShape19 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP19_1 (lpPass_from_nineFast nineOuterRepairShape19 (shapeKnown 9 nineOuterRepairShape19)
    (outerFixed nineOuterRepairShape19 487 none) nineOuterRepairLP19_1 nineOuterRepairMask19 nineOuterRepairMask19OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP19_2 : ShapeLPCombo 9 := [
  (10, .score 0), (22, .score 2), (23, .score 3), (22, .score 7), (22, .score 8),
  (900, .known 511), (628, .known 510), (800, .known 509), (367, .fixed 505 true)]

def nineOuterRepairCase19_2 : NineOuterCase nineOuterRepairShape19 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP19_2 (lpPass_from_nineFast nineOuterRepairShape19 (shapeKnown 9 nineOuterRepairShape19)
    (outerFixed nineOuterRepairShape19 505 none) nineOuterRepairLP19_2 nineOuterRepairMask19 nineOuterRepairMask19OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP19_3 : ShapeLPCombo 9 := [
  (33, .score 2), (22, .score 3), (22, .score 7), (22, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase19_3 : NineOuterCase nineOuterRepairShape19 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP19_3 (lpPass_from_nineFast nineOuterRepairShape19 (shapeKnown 9 nineOuterRepairShape19)
    (outerFixed nineOuterRepairShape19 508 none) nineOuterRepairLP19_3 nineOuterRepairMask19 nineOuterRepairMask19OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
