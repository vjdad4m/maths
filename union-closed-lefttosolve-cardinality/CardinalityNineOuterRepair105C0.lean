import CardinalityNineOuterRepair105Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP105_0 : ShapeLPCombo 9 := [
  (11, .score 0), (29, .score 2), (16, .score 4), (16, .score 5), (16, .score 7),
  (13, .score 8), (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 447), (510, .fixed 191 true)]

def nineOuterRepairCase105_0 : NineOuterCase nineOuterRepairShape105 where
  d := 191
  a := none
  proof := .leaf nineOuterRepairLP105_0 (lpPass_from_nineFast nineOuterRepairShape105 (shapeKnown 9 nineOuterRepairShape105)
    (outerFixed nineOuterRepairShape105 191 none) nineOuterRepairLP105_0 nineOuterRepairMask105 nineOuterRepairMask105OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP105_1 : ShapeLPCombo 9 := [
  (6, .score 0), (20, .score 2), (19, .score 4), (19, .score 5), (19, .score 7),
  (19, .score 8), (900, .known 511), (701, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 447), (700, .fixed 439 true)]

def nineOuterRepairCase105_1 : NineOuterCase nineOuterRepairShape105 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP105_1 (lpPass_from_nineFast nineOuterRepairShape105 (shapeKnown 9 nineOuterRepairShape105)
    (outerFixed nineOuterRepairShape105 439 none) nineOuterRepairLP105_1 nineOuterRepairMask105 nineOuterRepairMask105OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP105_2 : ShapeLPCombo 9 := [
  (6, .score 0), (20, .score 2), (19, .score 4), (19, .score 5), (19, .score 7),
  (19, .score 8), (900, .known 511), (701, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 447), (700, .fixed 445 true)]

def nineOuterRepairCase105_2 : NineOuterCase nineOuterRepairShape105 where
  d := 445
  a := none
  proof := .leaf nineOuterRepairLP105_2 (lpPass_from_nineFast nineOuterRepairShape105 (shapeKnown 9 nineOuterRepairShape105)
    (outerFixed nineOuterRepairShape105 445 none) nineOuterRepairLP105_2 nineOuterRepairMask105 nineOuterRepairMask105OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP105_3 : ShapeLPCombo 9 := [
  (26, .score 2), (19, .score 4), (19, .score 5), (19, .score 7), (19, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 509), (800, .known 503), (800, .known 447),
  (700, .fixed 446 true)]

def nineOuterRepairCase105_3 : NineOuterCase nineOuterRepairShape105 where
  d := 446
  a := none
  proof := .leaf nineOuterRepairLP105_3 (lpPass_from_nineFast nineOuterRepairShape105 (shapeKnown 9 nineOuterRepairShape105)
    (outerFixed nineOuterRepairShape105 446 none) nineOuterRepairLP105_3 nineOuterRepairMask105 nineOuterRepairMask105OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP105_4 : ShapeLPCombo 9 := [
  (6, .score 0), (20, .score 2), (19, .score 4), (19, .score 5), (19, .score 7),
  (19, .score 8), (900, .known 511), (701, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 447), (398, .fixed 505 true)]

def nineOuterRepairCase105_4 : NineOuterCase nineOuterRepairShape105 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP105_4 (lpPass_from_nineFast nineOuterRepairShape105 (shapeKnown 9 nineOuterRepairShape105)
    (outerFixed nineOuterRepairShape105 505 none) nineOuterRepairLP105_4 nineOuterRepairMask105 nineOuterRepairMask105OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP105_5 : ShapeLPCombo 9 := [
  (26, .score 2), (19, .score 4), (19, .score 5), (19, .score 7), (19, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 509), (800, .known 503), (800, .known 447),
  (700, .fixed 508 true)]

def nineOuterRepairCase105_5 : NineOuterCase nineOuterRepairShape105 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP105_5 (lpPass_from_nineFast nineOuterRepairShape105 (shapeKnown 9 nineOuterRepairShape105)
    (outerFixed nineOuterRepairShape105 508 none) nineOuterRepairLP105_5 nineOuterRepairMask105 nineOuterRepairMask105OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
