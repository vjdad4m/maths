import CardinalityNineOuterRepair135Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP135_0 : ShapeLPCombo 9 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (15, .score 3), (6, .score 4),
  (10, .score 5), (25, .score 6), (28, .union 25 22), (9, .union 26 13), (24, .union 27 7),
  (30, .union 30 21), (21, .union 30 23), (13, .union 35 28), (10, .union 38 25), (9, .union 39 26),
  (90, .union 41 14), (72, .union 42 37), (54, .union 44 21), (9, .union 45 27), (29, .union 51 29),
  (61, .union 52 19), (53, .union 52 26), (1, .union 53 23), (8, .union 53 28), (22, .union 54 29),
  (29, .union 57 23), (62, .union 57 50), (9, .union 58 46), (82, .union 58 53), (9, .union 60 43),
  (62, .union 60 51), (83, .union 448 25), (70, .union 448 28), (25, .union 448 49), (25, .union 448 50),
  (23, .union 448 54), (90, .union 449 11), (52, .union 449 13), (83, .union 450 19), (11, .union 450 22),
  (48, .union 450 52), (13, .union 452 28), (68, .union 452 49), (61, .union 452 56), (50, .union 456 42),
  (92, .union 456 49), (66, .union 464 7), (111, .union 464 38), (46, .union 464 54), (30, .union 465 13),
  (70, .union 465 21), (100, .union 466 56), (18, .union 468 44), (82, .union 468 50), (83, .union 472 26),
  (17, .union 472 27), (108, .union 480 35), (31, .union 480 41), (23, .union 480 52), (19, .union 480 60),
  (49, .union 481 44), (49, .union 482 37), (49, .union 484 28), (33, .union 488 25), (16, .union 488 50),
  (10, .union 496 19), (114, .union 496 22), (25, .union 496 56), (900, .known 511), (549, .known 510),
  (549, .known 509), (549, .known 507), (549, .known 503), (703, .known 495), (625, .known 479),
  (461, .fixed 463 true), (166, .fixed 502 false)]

def nineOuterRepairCase135_0 : NineOuterCase nineOuterRepairShape135 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP135_0 (lpPass_from_nineFast nineOuterRepairShape135 (shapeKnown 9 nineOuterRepairShape135)
    (outerFixed nineOuterRepairShape135 463 none) nineOuterRepairLP135_0 nineOuterRepairMask135 nineOuterRepairMask135OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
