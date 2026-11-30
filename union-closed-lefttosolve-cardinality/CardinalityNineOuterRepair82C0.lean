import CardinalityNineOuterRepair82Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP82_0 : ShapeLPCombo 9 := [
  (13, .score 0), (28, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (900, .known 511), (575, .known 510), (800, .known 509), (800, .known 503),
  (478, .fixed 127 true)]

def nineOuterRepairCase82_0 : NineOuterCase nineOuterRepairShape82 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP82_0 (lpPass_from_nineFast nineOuterRepairShape82 (shapeKnown 9 nineOuterRepairShape82)
    (outerFixed nineOuterRepairShape82 127 none) nineOuterRepairLP82_0 nineOuterRepairMask82 nineOuterRepairMask82OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP82_1 : ShapeLPCombo 9 := [
  (10, .score 0), (28, .score 2), (17, .score 4), (17, .score 5), (10, .score 6),
  (17, .score 7), (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503),
  (548, .fixed 439 true)]

def nineOuterRepairCase82_1 : NineOuterCase nineOuterRepairShape82 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP82_1 (lpPass_from_nineFast nineOuterRepairShape82 (shapeKnown 9 nineOuterRepairShape82)
    (outerFixed nineOuterRepairShape82 439 none) nineOuterRepairLP82_1 nineOuterRepairMask82 nineOuterRepairMask82OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP82_2 : ShapeLPCombo 9 := [
  (13, .score 0), (29, .score 2), (14, .score 4), (14, .score 5), (14, .score 6),
  (16, .score 7), (900, .known 511), (584, .known 510), (800, .known 509), (800, .known 503),
  (700, .fixed 501 true)]

def nineOuterRepairCase82_2 : NineOuterCase nineOuterRepairShape82 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP82_2 (lpPass_from_nineFast nineOuterRepairShape82 (shapeKnown 9 nineOuterRepairShape82)
    (outerFixed nineOuterRepairShape82 501 none) nineOuterRepairLP82_2 nineOuterRepairMask82 nineOuterRepairMask82OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP82_3 : ShapeLPCombo 9 := [
  (9, .score 0), (27, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (19, .score 7), (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 503),
  (564, .fixed 502 true)]

def nineOuterRepairCase82_3 : NineOuterCase nineOuterRepairShape82 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP82_3 (lpPass_from_nineFast nineOuterRepairShape82 (shapeKnown 9 nineOuterRepairShape82)
    (outerFixed nineOuterRepairShape82 502 none) nineOuterRepairLP82_3 nineOuterRepairMask82 nineOuterRepairMask82OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP82_4 : ShapeLPCombo 9 := [
  (11, .score 0), (26, .score 2), (14, .score 4), (15, .score 5), (15, .score 6),
  (18, .score 7), (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 503),
  (303, .fixed 505 true)]

def nineOuterRepairCase82_4 : NineOuterCase nineOuterRepairShape82 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP82_4 (lpPass_from_nineFast nineOuterRepairShape82 (shapeKnown 9 nineOuterRepairShape82)
    (outerFixed nineOuterRepairShape82 505 none) nineOuterRepairLP82_4 nineOuterRepairMask82 nineOuterRepairMask82OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP82_5 : ShapeLPCombo 9 := [
  (9, .score 0), (27, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (19, .score 7), (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 503),
  (564, .fixed 508 true)]

def nineOuterRepairCase82_5 : NineOuterCase nineOuterRepairShape82 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP82_5 (lpPass_from_nineFast nineOuterRepairShape82 (shapeKnown 9 nineOuterRepairShape82)
    (outerFixed nineOuterRepairShape82 508 none) nineOuterRepairLP82_5 nineOuterRepairMask82 nineOuterRepairMask82OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
