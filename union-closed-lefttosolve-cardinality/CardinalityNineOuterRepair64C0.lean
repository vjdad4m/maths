import CardinalityNineOuterRepair64Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP64_0 : ShapeLPCombo 9 := [
  (10, .score 0), (28, .score 2), (17, .score 4), (17, .score 5), (27, .score 8),
  (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 319 true)]

def nineOuterRepairCase64_0 : NineOuterCase nineOuterRepairShape64 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP64_0 (lpPass_from_nineFast nineOuterRepairShape64 (shapeKnown 9 nineOuterRepairShape64)
    (outerFixed nineOuterRepairShape64 319 none) nineOuterRepairLP64_0 nineOuterRepairMask64 nineOuterRepairMask64OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP64_1 : ShapeLPCombo 9 := [
  (12, .score 0), (29, .score 2), (17, .score 4), (14, .score 5), (29, .score 8),
  (900, .known 511), (601, .known 510), (800, .known 509), (800, .known 503), (486, .fixed 471 true)]

def nineOuterRepairCase64_1 : NineOuterCase nineOuterRepairShape64 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP64_1 (lpPass_from_nineFast nineOuterRepairShape64 (shapeKnown 9 nineOuterRepairShape64)
    (outerFixed nineOuterRepairShape64 471 none) nineOuterRepairLP64_1 nineOuterRepairMask64 nineOuterRepairMask64OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP64_2 : ShapeLPCombo 9 := [
  (10, .score 0), (28, .score 2), (17, .score 4), (17, .score 5), (27, .score 8),
  (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase64_2 : NineOuterCase nineOuterRepairShape64 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP64_2 (lpPass_from_nineFast nineOuterRepairShape64 (shapeKnown 9 nineOuterRepairShape64)
    (outerFixed nineOuterRepairShape64 501 none) nineOuterRepairLP64_2 nineOuterRepairMask64 nineOuterRepairMask64OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP64_3 : ShapeLPCombo 9 := [
  (24, .score 2), (21, .score 4), (21, .score 5), (33, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase64_3 : NineOuterCase nineOuterRepairShape64 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP64_3 (lpPass_from_nineFast nineOuterRepairShape64 (shapeKnown 9 nineOuterRepairShape64)
    (outerFixed nineOuterRepairShape64 502 none) nineOuterRepairLP64_3 nineOuterRepairMask64 nineOuterRepairMask64OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP64_4 : ShapeLPCombo 9 := [
  (2, .score 0), (21, .score 2), (21, .score 4), (21, .score 5), (34, .score 8),
  (900, .known 511), (773, .known 510), (800, .known 509), (800, .known 503), (379, .fixed 505 true)]

def nineOuterRepairCase64_4 : NineOuterCase nineOuterRepairShape64 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP64_4 (lpPass_from_nineFast nineOuterRepairShape64 (shapeKnown 9 nineOuterRepairShape64)
    (outerFixed nineOuterRepairShape64 505 none) nineOuterRepairLP64_4 nineOuterRepairMask64 nineOuterRepairMask64OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP64_5 : ShapeLPCombo 9 := [
  (24, .score 2), (21, .score 4), (21, .score 5), (33, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 508 true)]

def nineOuterRepairCase64_5 : NineOuterCase nineOuterRepairShape64 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP64_5 (lpPass_from_nineFast nineOuterRepairShape64 (shapeKnown 9 nineOuterRepairShape64)
    (outerFixed nineOuterRepairShape64 508 none) nineOuterRepairLP64_5 nineOuterRepairMask64 nineOuterRepairMask64OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
