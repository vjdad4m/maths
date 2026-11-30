import CardinalityNineOuterRepair119Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP119_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (23, .score 5), (20, .score 7), (25, .union 25 22), (25, .union 97 13), (14, .union 97 28),
  (25, .union 98 11), (33, .union 98 13), (25, .union 98 14), (25, .union 98 22), (73, .union 100 19),
  (17, .union 101 21), (74, .union 101 22), (25, .union 102 7), (66, .union 102 30), (70, .union 104 7),
  (38, .union 104 22), (25, .union 104 25), (45, .union 105 15), (70, .union 106 27), (25, .union 108 28),
  (25, .union 108 30), (75, .union 113 13), (16, .union 113 26), (40, .union 114 21), (51, .union 114 25),
  (58, .union 116 14), (8, .union 116 21), (25, .union 116 105), (45, .union 385 14), (45, .union 385 98),
  (34, .union 385 100), (52, .union 385 112), (123, .union 386 28), (55, .union 386 100), (91, .union 387 99),
  (20, .union 388 25), (34, .union 388 26), (123, .union 388 97), (111, .union 389 26), (36, .union 392 19),
  (96, .union 392 21), (45, .union 392 112), (111, .union 393 390), (91, .union 394 29), (20, .union 394 106),
  (53, .union 396 19), (20, .union 396 105), (8, .union 396 120), (101, .union 400 11), (28, .union 400 13),
  (8, .union 400 98), (41, .union 400 108), (91, .union 401 23), (20, .union 401 27), (66, .union 402 7),
  (45, .union 402 15), (36, .union 404 11), (12, .union 404 25), (64, .union 404 112), (28, .union 408 104),
  (83, .union 408 120), (33, .union 480 14), (28, .union 480 25), (20, .union 480 387), (30, .union 480 396),
  (900, .known 511), (607, .known 510), (607, .known 509), (607, .known 507), (607, .known 503),
  (607, .known 495), (393, .fixed 127 true)]

def nineOuterRepairCase119_0 : NineOuterCase nineOuterRepairShape119 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP119_0 (lpPass_from_nineFast nineOuterRepairShape119 (shapeKnown 9 nineOuterRepairShape119)
    (outerFixed nineOuterRepairShape119 127 none) nineOuterRepairLP119_0 nineOuterRepairMask119 nineOuterRepairMask119OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP119_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (10, .score 4),
  (23, .score 5), (23, .score 7), (16, .union 97 13), (30, .union 97 14), (108, .union 97 22),
  (16, .union 98 11), (145, .union 98 13), (59, .union 99 23), (13, .union 99 30), (25, .union 100 7),
  (9, .union 100 21), (50, .union 100 26), (43, .union 101 27), (48, .union 101 28), (36, .union 102 26),
  (55, .union 102 28), (16, .union 104 14), (109, .union 104 21), (45, .union 105 22), (65, .union 106 25),
  (33, .union 106 27), (45, .union 108 23), (16, .union 108 30), (59, .union 112 11), (9, .union 112 19),
  (9, .union 112 22), (77, .union 116 11), (8, .union 116 27), (84, .union 385 14), (77, .union 385 100),
  (14, .union 386 27), (111, .union 386 29), (36, .union 386 120), (73, .union 387 15), (11, .union 387 28),
  (7, .union 387 97), (15, .union 388 19), (9, .union 388 22), (112, .union 388 25), (91, .union 389 26),
  (64, .union 390 28), (16, .union 392 11), (16, .union 392 14), (119, .union 392 19), (16, .union 392 104),
  (18, .union 393 14), (11, .union 393 19), (53, .union 393 105), (12, .union 394 27), (86, .union 394 112),
  (44, .union 396 21), (38, .union 396 108), (16, .union 396 393), (136, .union 400 7), (9, .union 400 21),
  (26, .union 400 104), (88, .union 401 113), (16, .union 401 390), (6, .union 402 13), (82, .union 402 30),
  (16, .union 402 113), (85, .union 404 114), (19, .union 404 116), (25, .union 408 15), (76, .union 408 120),
  (11, .union 408 390), (2, .union 480 14), (17, .union 480 19), (18, .union 480 99), (9, .union 480 112),
  (19, .union 480 114), (25, .union 480 388), (900, .known 511), (607, .known 510), (607, .known 509),
  (607, .known 507), (621, .known 503), (632, .known 495), (393, .fixed 487 true)]

def nineOuterRepairCase119_1 : NineOuterCase nineOuterRepairShape119 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP119_1 (lpPass_from_nineFast nineOuterRepairShape119 (shapeKnown 9 nineOuterRepairShape119)
    (outerFixed nineOuterRepairShape119 487 none) nineOuterRepairLP119_1 nineOuterRepairMask119 nineOuterRepairMask119OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
