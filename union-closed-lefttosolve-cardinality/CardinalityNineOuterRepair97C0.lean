import CardinalityNineOuterRepair97Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP97_0 : ShapeLPCombo 9 := [
  (28, .score 2), (28, .score 4), (28, .score 6), (17, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (800, .known 479), (450, .fixed 127 true)]

def nineOuterRepairCase97_0 : NineOuterCase nineOuterRepairShape97 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP97_0 (lpPass_from_nineFast nineOuterRepairShape97 (shapeKnown 9 nineOuterRepairShape97)
    (outerFixed nineOuterRepairShape97 127 none) nineOuterRepairLP97_0 nineOuterRepairMask97 nineOuterRepairMask97OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP97_1 : ShapeLPCombo 9 := [
  (10, .score 0), (24, .score 2), (24, .score 4), (22, .score 6), (21, .score 7),
  (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503), (800, .known 479),
  (371, .fixed 415 true)]

def nineOuterRepairCase97_1 : NineOuterCase nineOuterRepairShape97 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP97_1 (lpPass_from_nineFast nineOuterRepairShape97 (shapeKnown 9 nineOuterRepairShape97)
    (outerFixed nineOuterRepairShape97 415 none) nineOuterRepairLP97_1 nineOuterRepairMask97 nineOuterRepairMask97OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP97_2 : ShapeLPCombo 9 := [
  (28, .score 2), (28, .score 4), (28, .score 6), (17, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (800, .known 479), (700, .fixed 471 true)]

def nineOuterRepairCase97_2 : NineOuterCase nineOuterRepairShape97 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP97_2 (lpPass_from_nineFast nineOuterRepairShape97 (shapeKnown 9 nineOuterRepairShape97)
    (outerFixed nineOuterRepairShape97 471 none) nineOuterRepairLP97_2 nineOuterRepairMask97 nineOuterRepairMask97OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP97_3 : ShapeLPCombo 9 := [
  (28, .score 2), (28, .score 4), (28, .score 6), (17, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (800, .known 479), (700, .fixed 478 true)]

def nineOuterRepairCase97_3 : NineOuterCase nineOuterRepairShape97 where
  d := 478
  a := none
  proof := .leaf nineOuterRepairLP97_3 (lpPass_from_nineFast nineOuterRepairShape97 (shapeKnown 9 nineOuterRepairShape97)
    (outerFixed nineOuterRepairShape97 478 none) nineOuterRepairLP97_3 nineOuterRepairMask97 nineOuterRepairMask97OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
