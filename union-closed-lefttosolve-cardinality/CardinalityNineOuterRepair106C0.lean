import CardinalityNineOuterRepair106Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP106_0 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 3), (22, .score 5), (21, .score 7), (13, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (800, .known 447),
  (510, .fixed 191 true)]

def nineOuterRepairCase106_0 : NineOuterCase nineOuterRepairShape106 where
  d := 191
  a := none
  proof := .leaf nineOuterRepairLP106_0 (lpPass_from_nineFast nineOuterRepairShape106 (shapeKnown 9 nineOuterRepairShape106)
    (outerFixed nineOuterRepairShape106 191 none) nineOuterRepairLP106_0 nineOuterRepairMask106 nineOuterRepairMask106OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP106_1 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 3), (22, .score 5), (13, .score 7), (21, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (800, .known 447),
  (700, .fixed 431 true)]

def nineOuterRepairCase106_1 : NineOuterCase nineOuterRepairShape106 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP106_1 (lpPass_from_nineFast nineOuterRepairShape106 (shapeKnown 9 nineOuterRepairShape106)
    (outerFixed nineOuterRepairShape106 431 none) nineOuterRepairLP106_1 nineOuterRepairMask106 nineOuterRepairMask106OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP106_2 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 3), (22, .score 5), (13, .score 7), (21, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (800, .known 447),
  (367, .fixed 463 true)]

def nineOuterRepairCase106_2 : NineOuterCase nineOuterRepairShape106 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP106_2 (lpPass_from_nineFast nineOuterRepairShape106 (shapeKnown 9 nineOuterRepairShape106)
    (outerFixed nineOuterRepairShape106 463 none) nineOuterRepairLP106_2 nineOuterRepairMask106 nineOuterRepairMask106OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP106_3 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 3), (22, .score 5), (13, .score 7), (21, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (800, .known 447),
  (700, .fixed 491 true)]

def nineOuterRepairCase106_3 : NineOuterCase nineOuterRepairShape106 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP106_3 (lpPass_from_nineFast nineOuterRepairShape106 (shapeKnown 9 nineOuterRepairShape106)
    (outerFixed nineOuterRepairShape106 491 none) nineOuterRepairLP106_3 nineOuterRepairMask106 nineOuterRepairMask106OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
