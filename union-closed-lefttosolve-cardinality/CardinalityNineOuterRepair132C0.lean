import CardinalityNineOuterRepair132Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP132_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (23, .score 6), (21, .score 7), (11, .union 29 11), (9, .union 67 11), (9, .union 69 7),
  (73, .union 69 11), (9, .union 70 14), (46, .union 70 19), (9, .union 73 25), (82, .union 76 19),
  (82, .union 81 13), (32, .union 82 13), (82, .union 84 14), (25, .union 88 14), (34, .union 88 19),
  (22, .union 97 21), (53, .union 97 22), (22, .union 97 70), (22, .union 97 82), (22, .union 97 88),
  (70, .union 99 15), (22, .union 100 22), (137, .union 100 25), (76, .union 102 23), (22, .union 104 13),
  (5, .union 105 7), (42, .union 105 29), (22, .union 105 67), (69, .union 106 28), (22, .union 106 82),
  (21, .union 108 67), (58, .union 113 26), (15, .union 113 102), (21, .union 114 105), (70, .union 114 108),
  (29, .union 116 67), (51, .union 120 27), (10, .union 385 27), (4, .union 385 70), (11, .union 385 97),
  (148, .union 385 98), (3, .union 386 28), (11, .union 386 98), (160, .union 386 112), (28, .union 387 15),
  (39, .union 387 27), (82, .union 388 74), (74, .union 388 101), (18, .union 388 113), (109, .union 389 26),
  (48, .union 390 73), (38, .union 390 116), (125, .union 392 7), (37, .union 392 21), (11, .union 392 104),
  (92, .union 393 22), (17, .union 393 101), (46, .union 394 29), (4, .union 396 19), (98, .union 396 30),
  (7, .union 396 97), (2, .union 400 15), (24, .union 400 23), (21, .union 400 99), (126, .union 400 104),
  (24, .union 401 73), (22, .union 401 390), (63, .union 401 394), (107, .union 402 21), (2, .union 402 30),
  (15, .union 404 11), (51, .union 404 14), (20, .union 404 25), (23, .union 404 116), (27, .union 408 7),
  (40, .union 408 120), (41, .union 408 387), (59, .union 448 11), (30, .union 448 13), (95, .union 480 28),
  (5, .union 480 82), (900, .known 511), (611, .known 510), (611, .known 509), (611, .known 507),
  (611, .known 503), (611, .known 495), (800, .known 479), (382, .fixed 127 true)]

def nineOuterRepairCase132_0 : NineOuterCase nineOuterRepairShape132 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP132_0 (lpPass_from_nineFast nineOuterRepairShape132 (shapeKnown 9 nineOuterRepairShape132)
    (outerFixed nineOuterRepairShape132 127 none) nineOuterRepairLP132_0 nineOuterRepairMask132 nineOuterRepairMask132OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP132_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (23, .score 6), (21, .score 7), (11, .union 19 13), (9, .union 67 7), (44, .union 70 19),
  (37, .union 70 23), (82, .union 76 11), (53, .union 81 11), (25, .union 84 11), (57, .union 84 13),
  (72, .union 88 13), (22, .union 97 7), (22, .union 97 13), (68, .union 97 14), (22, .union 97 19),
  (22, .union 97 21), (5, .union 98 13), (22, .union 98 14), (22, .union 98 22), (63, .union 98 25),
  (47, .union 98 29), (91, .union 99 15), (71, .union 100 25), (39, .union 100 26), (27, .union 100 27),
  (22, .union 100 28), (7, .union 101 11), (9, .union 101 15), (71, .union 104 19), (89, .union 104 22),
  (7, .union 105 22), (65, .union 105 30), (46, .union 106 27), (9, .union 108 21), (35, .union 108 30),
  (135, .union 112 7), (6, .union 112 25), (44, .union 114 23), (27, .union 116 25), (16, .union 120 14),
  (73, .union 120 101), (46, .union 385 14), (127, .union 385 26), (135, .union 386 21), (38, .union 386 73),
  (82, .union 387 69), (14, .union 388 29), (82, .union 388 74), (29, .union 388 81), (19, .union 388 105),
  (18, .union 388 112), (2, .union 389 101), (18, .union 390 23), (91, .union 390 102), (48, .union 392 22),
  (43, .union 392 73), (82, .union 392 82), (26, .union 393 27), (83, .union 393 28), (2, .union 394 120),
  (107, .union 394 389), (73, .union 400 67), (10, .union 400 88), (44, .union 400 106), (46, .union 400 108),
  (91, .union 401 113), (18, .union 401 396), (18, .union 402 114), (91, .union 402 396), (14, .union 404 14),
  (3, .union 404 97), (28, .union 404 114), (64, .union 404 116), (38, .union 408 29), (62, .union 448 28),
  (27, .union 448 387), (18, .union 480 19), (11, .union 480 388), (71, .union 480 408), (900, .known 511),
  (611, .known 510), (611, .known 509), (611, .known 507), (611, .known 503), (611, .known 495),
  (800, .known 479), (352, .fixed 415 true)]

def nineOuterRepairCase132_1 : NineOuterCase nineOuterRepairShape132 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP132_1 (lpPass_from_nineFast nineOuterRepairShape132 (shapeKnown 9 nineOuterRepairShape132)
    (outerFixed nineOuterRepairShape132 415 none) nineOuterRepairLP132_1 nineOuterRepairMask132 nineOuterRepairMask132OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP132_2 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (24, .score 6), (22, .score 7), (7, .union 67 11), (5, .union 69 7), (70, .union 69 11),
  (75, .union 70 28), (31, .union 73 7), (7, .union 73 13), (27, .union 76 27), (16, .union 76 30),
  (39, .union 76 67), (82, .union 81 7), (67, .union 82 13), (7, .union 82 26), (7, .union 82 70),
  (58, .union 84 19), (1, .union 88 14), (74, .union 88 21), (6, .union 88 69), (19, .union 97 21),
  (67, .union 97 22), (20, .union 98 11), (20, .union 98 22), (57, .union 99 28), (20, .union 100 13),
  (95, .union 100 25), (20, .union 101 98), (91, .union 102 30), (14, .union 104 7), (113, .union 104 19),
  (31, .union 104 21), (91, .union 105 15), (70, .union 106 101), (20, .union 108 22), (22, .union 108 29),
  (62, .union 112 11), (6, .union 112 26), (1, .union 112 101), (26, .union 113 29), (58, .union 114 14),
  (33, .union 114 23), (16, .union 116 15), (75, .union 116 23), (5, .union 120 22), (112, .union 385 14),
  (59, .union 385 26), (47, .union 386 21), (39, .union 386 28), (41, .union 386 73), (43, .union 386 100),
  (34, .union 387 99), (99, .union 388 26), (72, .union 388 97), (76, .union 390 25), (82, .union 392 74),
  (89, .union 392 112), (48, .union 393 22), (36, .union 393 67), (2, .union 393 73), (39, .union 394 7),
  (59, .union 396 29), (48, .union 396 108), (49, .union 400 13), (24, .union 400 84), (98, .union 400 98),
  (11, .union 401 11), (65, .union 401 113), (31, .union 401 390), (5, .union 402 13), (80, .union 402 27),
  (21, .union 402 106), (73, .union 404 387), (21, .union 404 393), (13, .union 404 394), (22, .union 408 13),
  (85, .union 408 120), (10, .union 448 22), (16, .union 448 389), (55, .union 448 394), (91, .union 480 389),
  (900, .known 511), (615, .known 510), (615, .known 509), (615, .known 507), (615, .known 503),
  (615, .known 495), (800, .known 479), (536, .fixed 463 true)]

def nineOuterRepairCase132_2 : NineOuterCase nineOuterRepairShape132 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP132_2 (lpPass_from_nineFast nineOuterRepairShape132 (shapeKnown 9 nineOuterRepairShape132)
    (outerFixed nineOuterRepairShape132 463 none) nineOuterRepairLP132_2 nineOuterRepairMask132 nineOuterRepairMask132OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP132_3 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (10, .score 3), (10, .score 4),
  (24, .score 6), (22, .score 7), (54, .union 67 15), (18, .union 67 21), (55, .union 73 19),
  (70, .union 74 30), (12, .union 74 70), (82, .union 81 11), (6, .union 84 7), (80, .union 88 7),
  (151, .union 97 14), (1, .union 97 28), (26, .union 98 11), (37, .union 98 13), (76, .union 98 21),
  (40, .union 99 25), (73, .union 100 19), (79, .union 101 26), (39, .union 102 69), (26, .union 104 13),
  (41, .union 104 19), (51, .union 104 21), (11, .union 104 25), (50, .union 105 84), (32, .union 108 26),
  (38, .union 108 29), (11, .union 112 26), (12, .union 112 27), (31, .union 112 29), (18, .union 113 82),
  (26, .union 113 84), (40, .union 114 23), (39, .union 114 27), (12, .union 114 102), (42, .union 116 30),
  (11, .union 116 88), (37, .union 116 106), (18, .union 120 14), (39, .union 120 99), (98, .union 385 22),
  (54, .union 385 100), (16, .union 386 15), (140, .union 386 28), (37, .union 387 28), (13, .union 387 98),
  (82, .union 388 76), (26, .union 388 100), (28, .union 388 102), (33, .union 388 104), (10, .union 389 7),
  (42, .union 389 26), (95, .union 390 25), (5, .union 390 385), (29, .union 392 15), (42, .union 392 29),
  (107, .union 392 112), (71, .union 393 22), (41, .union 393 105), (64, .union 394 7), (48, .union 394 389),
  (21, .union 396 108), (1, .union 400 29), (60, .union 400 70), (64, .union 400 82), (54, .union 400 106),
  (65, .union 401 13), (47, .union 401 113), (40, .union 402 13), (60, .union 402 23), (12, .union 402 73),
  (46, .union 404 11), (32, .union 404 25), (33, .union 404 69), (61, .union 408 27), (13, .union 408 120),
  (50, .union 408 387), (15, .union 409 26), (15, .union 410 11), (15, .union 412 73), (25, .union 448 21),
  (33, .union 448 120), (12, .union 448 385), (12, .union 448 386), (91, .union 480 396), (900, .known 511),
  (605, .known 510), (605, .known 509), (605, .known 507), (628, .known 503), (628, .known 495),
  (800, .known 479), (397, .fixed 487 true)]

def nineOuterRepairCase132_3 : NineOuterCase nineOuterRepairShape132 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP132_3 (lpPass_from_nineFast nineOuterRepairShape132 (shapeKnown 9 nineOuterRepairShape132)
    (outerFixed nineOuterRepairShape132 487 none) nineOuterRepairLP132_3 nineOuterRepairMask132 nineOuterRepairMask132OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
