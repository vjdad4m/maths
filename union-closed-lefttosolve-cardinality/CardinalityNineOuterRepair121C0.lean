import CardinalityNineOuterRepair121Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP121_0 : ShapeLPCombo 9 := [
  (11, .score 0), (22, .score 2), (22, .score 4), (22, .score 6), (22, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 503), (800, .known 479),
  (800, .known 383), (367, .fixed 127 true)]

def nineOuterRepairCase121_0 : NineOuterCase nineOuterRepairShape121 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP121_0 (lpPass_from_nineFast nineOuterRepairShape121 (shapeKnown 9 nineOuterRepairShape121)
    (outerFixed nineOuterRepairShape121 127 none) nineOuterRepairLP121_0 nineOuterRepairMask121 nineOuterRepairMask121OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP121_1 : ShapeLPCombo 9 := [
  (11, .score 0), (22, .score 2), (22, .score 4), (22, .score 6), (22, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 503), (800, .known 479),
  (800, .known 383), (700, .fixed 351 true)]

def nineOuterRepairCase121_1 : NineOuterCase nineOuterRepairShape121 where
  d := 351
  a := none
  proof := .leaf nineOuterRepairLP121_1 (lpPass_from_nineFast nineOuterRepairShape121 (shapeKnown 9 nineOuterRepairShape121)
    (outerFixed nineOuterRepairShape121 351 none) nineOuterRepairLP121_1 nineOuterRepairMask121 nineOuterRepairMask121OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP121_2 : ShapeLPCombo 9 := [
  (9, .score 0), (23, .score 2), (23, .score 4), (23, .score 6), (23, .score 8),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 503), (800, .known 479),
  (800, .known 383), (564, .fixed 382 true)]

def nineOuterRepairCase121_2 : NineOuterCase nineOuterRepairShape121 where
  d := 382
  a := none
  proof := .leaf nineOuterRepairLP121_2 (lpPass_from_nineFast nineOuterRepairShape121 (shapeKnown 9 nineOuterRepairShape121)
    (outerFixed nineOuterRepairShape121 382 none) nineOuterRepairLP121_2 nineOuterRepairMask121 nineOuterRepairMask121OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
