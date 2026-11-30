import CardinalityNineOuterRepair104Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP104_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (28, .score 3), (18, .score 5), (18, .score 6),
  (17, .score 7), (900, .known 511), (645, .known 510), (645, .known 509), (800, .known 507),
  (800, .known 495), (442, .fixed 127 true)]

def nineOuterRepairCase104_0 : NineOuterCase nineOuterRepairShape104 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP104_0 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 127 none) nineOuterRepairLP104_0 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP104_1 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (28, .score 3), (19, .score 5), (18, .score 6),
  (18, .score 7), (900, .known 511), (650, .known 510), (650, .known 509), (800, .known 507),
  (800, .known 495), (435, .fixed 431 true)]

def nineOuterRepairCase104_1 : NineOuterCase nineOuterRepairShape104 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP104_1 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 431 none) nineOuterRepairLP104_1 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP104_2 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (27, .score 3), (18, .score 5), (18, .score 6),
  (18, .score 7), (900, .known 511), (645, .known 510), (645, .known 509), (800, .known 507),
  (800, .known 495), (700, .fixed 491 true)]

def nineOuterRepairCase104_2 : NineOuterCase nineOuterRepairShape104 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP104_2 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 491 none) nineOuterRepairLP104_2 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP104_3 : ShapeLPCombo 9 := [
  (9, .score 0), (8, .score 1), (28, .score 3), (18, .score 5), (18, .score 6),
  (18, .score 7), (900, .known 511), (645, .known 510), (663, .known 509), (800, .known 507),
  (800, .known 495), (579, .fixed 493 true)]

def nineOuterRepairCase104_3 : NineOuterCase nineOuterRepairShape104 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP104_3 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 493 none) nineOuterRepairLP104_3 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP104_4 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (27, .score 3), (18, .score 5), (18, .score 6),
  (18, .score 7), (900, .known 511), (645, .known 510), (645, .known 509), (800, .known 507),
  (800, .known 495), (291, .fixed 499 true)]

def nineOuterRepairCase104_4 : NineOuterCase nineOuterRepairShape104 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP104_4 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 499 none) nineOuterRepairLP104_4 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP104_5 : ShapeLPCombo 9 := [
  (9, .score 0), (8, .score 1), (28, .score 3), (18, .score 5), (18, .score 6),
  (18, .score 7), (900, .known 511), (645, .known 510), (663, .known 509), (800, .known 507),
  (800, .known 495), (579, .fixed 505 true)]

def nineOuterRepairCase104_5 : NineOuterCase nineOuterRepairShape104 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP104_5 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 505 none) nineOuterRepairLP104_5 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
