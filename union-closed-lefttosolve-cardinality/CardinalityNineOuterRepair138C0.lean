import CardinalityNineOuterRepair138Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP138_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (14, .score 4),
  (14, .score 5), (14, .score 6), (16, .score 7), (56, .union 49 13), (72, .union 49 14),
  (21, .union 50 15), (56, .union 51 11), (20, .union 53 7), (56, .union 56 14), (46, .union 57 15),
  (57, .union 58 15), (14, .union 60 11), (56, .union 81 7), (28, .union 81 11), (44, .union 81 14),
  (62, .union 84 11), (105, .union 88 7), (1, .union 88 14), (22, .union 97 11), (8, .union 108 14),
  (102, .union 112 13), (57, .union 385 105), (57, .union 385 106), (33, .union 385 108), (23, .union 385 113),
  (23, .union 385 116), (23, .union 385 120), (128, .union 386 52), (16, .union 386 54), (33, .union 386 56),
  (40, .union 386 85), (11, .union 387 53), (57, .union 387 83), (57, .union 387 99), (22, .union 387 104),
  (23, .union 387 114), (88, .union 388 82), (81, .union 388 97), (48, .union 388 98), (41, .union 389 54),
  (41, .union 389 82), (23, .union 389 88), (26, .union 389 97), (38, .union 389 101), (17, .union 390 85),
  (57, .union 390 86), (57, .union 390 102), (19, .union 391 101), (1, .union 392 51), (67, .union 392 84),
  (21, .union 392 98), (128, .union 392 100), (11, .union 393 57), (57, .union 393 89), (30, .union 394 50),
  (40, .union 394 56), (43, .union 394 60), (57, .union 394 90), (60, .union 395 98), (23, .union 395 104),
  (77, .union 396 50), (16, .union 396 108), (26, .union 397 53), (57, .union 397 92), (83, .union 398 104),
  (155, .union 399 19), (155, .union 399 21), (155, .union 399 22), (91, .union 399 23), (155, .union 399 25),
  (155, .union 399 26), (91, .union 399 27), (155, .union 399 28), (91, .union 399 29), (91, .union 399 30),
  (155, .union 399 35), (155, .union 399 37), (155, .union 399 38), (91, .union 399 39), (155, .union 399 41),
  (155, .union 399 42), (91, .union 399 43), (155, .union 399 44), (91, .union 399 45), (91, .union 399 46),
  (155, .union 399 67), (155, .union 399 69), (155, .union 399 70), (91, .union 399 71), (155, .union 399 73),
  (155, .union 399 74), (91, .union 399 75), (155, .union 399 76), (91, .union 399 77), (91, .union 399 78),
  (190, .union 400 399), (137, .union 401 399), (137, .union 402 399), (41, .union 403 399), (137, .union 404 399),
  (41, .union 405 399), (41, .union 406 399), (137, .union 408 399), (41, .union 409 399), (41, .union 410 399),
  (41, .union 412 399), (190, .union 416 399), (137, .union 417 399), (137, .union 418 399), (41, .union 419 399),
  (137, .union 420 399), (41, .union 421 399), (41, .union 422 399), (137, .union 424 399), (41, .union 425 399),
  (41, .union 426 399), (41, .union 428 399), (103, .union 432 393), (190, .union 448 399), (137, .union 449 399),
  (137, .union 450 399), (41, .union 451 399), (137, .union 452 399), (41, .union 453 399), (41, .union 454 399),
  (137, .union 456 399), (41, .union 457 399), (41, .union 458 399), (41, .union 460 399), (23, .union 464 13),
  (2, .union 464 389), (78, .union 464 396), (39, .union 480 390), (64, .union 480 391), (900, .known 511),
  (623, .known 510), (623, .known 509), (623, .known 507), (623, .known 503), (559, .known 495),
  (559, .known 479), (559, .known 447), (464, .fixed 127 true), (2004, .fixed 415 false), (2004, .fixed 431 false),
  (2004, .fixed 463 false), (6881, .fixed 399 true)]

def nineOuterRepairCase138_0 : NineOuterCase nineOuterRepairShape138 where
  d := 127
  a := (some 399)
  proof := .leaf nineOuterRepairLP138_0 (lpPass_from_nineFast nineOuterRepairShape138 (shapeKnown 9 nineOuterRepairShape138)
    (outerFixed nineOuterRepairShape138 127 (some 399)) nineOuterRepairLP138_0 nineOuterRepairMask138 nineOuterRepairMask138OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP138_1 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (14, .score 3), (14, .score 4),
  (14, .score 5), (18, .score 7), (57, .union 28 19), (16, .union 37 25), (43, .union 41 19),
  (50, .union 41 28), (14, .union 42 19), (77, .union 56 35), (209, .union 67 63), (209, .union 69 63),
  (209, .union 70 63), (132, .union 71 63), (209, .union 73 63), (209, .union 74 63), (132, .union 75 63),
  (209, .union 76 63), (132, .union 77 63), (132, .union 78 63), (209, .union 81 63), (209, .union 82 63),
  (132, .union 83 63), (209, .union 84 63), (132, .union 85 63), (132, .union 86 63), (209, .union 88 63),
  (132, .union 89 63), (132, .union 90 63), (132, .union 92 63), (209, .union 97 63), (209, .union 98 63),
  (132, .union 99 63), (209, .union 100 63), (132, .union 101 63), (132, .union 102 63), (209, .union 104 63),
  (132, .union 105 63), (132, .union 106 63), (132, .union 108 63), (209, .union 112 63), (132, .union 113 63),
  (132, .union 114 63), (132, .union 116 63), (132, .union 120 63), (50, .union 385 7), (114, .union 385 14),
  (14, .union 385 21), (50, .union 386 26), (64, .union 386 44), (64, .union 386 49), (36, .union 388 21),
  (41, .union 388 42), (100, .union 388 50), (36, .union 389 56), (14, .union 392 50), (114, .union 392 52),
  (50, .union 392 390), (5, .union 393 7), (5, .union 393 28), (55, .union 394 389), (114, .union 400 11),
  (59, .union 400 42), (36, .union 401 26), (23, .union 402 396), (9, .union 408 54), (9, .union 408 58),
  (50, .union 416 44), (50, .union 416 49), (45, .union 416 387), (5, .union 417 51), (50, .union 417 393),
  (27, .union 418 7), (5, .union 418 417), (23, .union 420 35), (9, .union 424 43), (82, .union 424 404),
  (45, .union 432 387), (5, .union 432 396), (36, .union 448 13), (61, .union 448 21), (68, .union 448 25),
  (9, .union 448 27), (9, .union 448 30), (68, .union 448 38), (20, .union 448 41), (114, .union 449 22),
  (2, .union 449 28), (45, .union 449 38), (9, .union 449 39), (36, .union 449 394), (55, .union 450 401),
  (9, .union 452 15), (9, .union 452 23), (27, .union 452 26), (9, .union 452 29), (14, .union 452 35),
  (36, .union 452 37), (9, .union 452 60), (32, .union 452 393), (68, .union 452 402), (32, .union 453 416),
  (68, .union 453 450), (32, .union 454 417), (2, .union 456 21), (34, .union 456 37), (9, .union 456 45),
  (59, .union 456 418), (41, .union 456 432), (68, .union 456 454), (41, .union 457 390), (9, .union 458 404),
  (59, .union 458 408), (32, .union 458 451), (27, .union 460 37), (5, .union 460 400), (77, .union 464 13),
  (5, .union 464 51), (64, .union 464 396), (68, .union 464 420), (14, .union 465 450), (9, .union 466 408),
  (7, .union 468 449), (11, .union 468 457), (30, .union 480 25), (48, .union 480 457), (68, .union 480 460),
  (68, .union 480 465), (32, .union 481 7), (68, .union 481 450), (18, .union 482 465), (82, .union 482 468),
  (23, .union 484 466), (77, .union 484 472), (9, .union 488 46), (9, .union 488 57), (5, .union 488 408),
  (9, .union 488 450), (68, .union 488 451), (9, .union 496 53), (68, .union 496 466), (23, .union 496 472),
  (900, .known 511), (568, .known 510), (568, .known 509), (568, .known 507), (568, .known 503),
  (568, .known 495), (568, .known 479), (800, .known 447), (5345, .fixed 127 false), (495, .fixed 415 true),
  (6136, .fixed 63 true)]

def nineOuterRepairCase138_1 : NineOuterCase nineOuterRepairShape138 where
  d := 415
  a := (some 63)
  proof := .leaf nineOuterRepairLP138_1 (lpPass_from_nineFast nineOuterRepairShape138 (shapeKnown 9 nineOuterRepairShape138)
    (outerFixed nineOuterRepairShape138 415 (some 63)) nineOuterRepairLP138_1 nineOuterRepairMask138 nineOuterRepairMask138OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP138_2 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (7, .score 4),
  (12, .score 5), (12, .score 6), (22, .score 7), (51, .union 46 39), (45, .union 69 41),
  (51, .union 73 14), (12, .union 97 74), (38, .union 99 42), (51, .union 100 35), (6, .union 100 77),
  (51, .union 102 42), (184, .union 111 19), (184, .union 111 21), (184, .union 111 22), (116, .union 111 23),
  (184, .union 111 25), (184, .union 111 26), (116, .union 111 27), (184, .union 111 28), (116, .union 111 29),
  (116, .union 111 30), (184, .union 111 49), (184, .union 111 50), (116, .union 111 51), (184, .union 111 52),
  (116, .union 111 53), (116, .union 111 54), (184, .union 111 56), (116, .union 111 57), (116, .union 111 58),
  (116, .union 111 60), (184, .union 111 81), (184, .union 111 82), (116, .union 111 83), (184, .union 111 84),
  (116, .union 111 85), (116, .union 111 86), (184, .union 111 88), (116, .union 111 89), (116, .union 111 90),
  (116, .union 111 92), (184, .union 112 111), (116, .union 113 111), (116, .union 114 111), (116, .union 116 111),
  (116, .union 120 111), (14, .union 385 14), (74, .union 385 38), (74, .union 385 45), (2, .union 385 77),
  (99, .union 386 37), (30, .union 386 38), (5, .union 386 39), (30, .union 386 67), (91, .union 387 76),
  (50, .union 388 73), (73, .union 388 74), (42, .union 388 98), (17, .union 389 11), (74, .union 389 15),
  (68, .union 390 11), (2, .union 390 37), (21, .union 390 97), (47, .union 392 38), (52, .union 392 70),
  (66, .union 392 77), (76, .union 393 97), (15, .union 393 108), (17, .union 394 69), (74, .union 394 78),
  (25, .union 396 7), (23, .union 396 75), (43, .union 396 97), (99, .union 400 35), (38, .union 400 70),
  (61, .union 400 76), (2, .union 401 7), (76, .union 401 41), (30, .union 401 67), (24, .union 401 101),
  (97, .union 402 44), (36, .union 402 99), (21, .union 403 37), (30, .union 404 37), (103, .union 404 104),
  (21, .union 406 70), (26, .union 408 11), (42, .union 408 42), (65, .union 408 100), (30, .union 416 41),
  (30, .union 416 44), (72, .union 416 69), (32, .union 416 105), (49, .union 417 104), (42, .union 417 105),
  (74, .union 418 43), (17, .union 418 69), (18, .union 420 39), (50, .union 420 101), (23, .union 420 102),
  (91, .union 424 67), (23, .union 432 46), (109, .union 432 98), (21, .union 433 13), (21, .union 434 412),
  (21, .union 436 14), (21, .union 440 42), (125, .union 448 7), (40, .union 448 11), (30, .union 449 73),
  (61, .union 449 106), (91, .union 450 13), (4, .union 452 44), (74, .union 452 71), (13, .union 452 106),
  (40, .union 456 13), (51, .union 456 75), (66, .union 464 14), (66, .union 464 74), (21, .union 465 73),
  (21, .union 466 70), (21, .union 468 70), (21, .union 472 410), (2, .union 480 35), (30, .union 480 100),
  (59, .union 480 108), (21, .union 496 44), (900, .known 511), (599, .known 510), (599, .known 509),
  (599, .known 507), (599, .known 503), (677, .known 495), (599, .known 479), (599, .known 447),
  (4696, .fixed 127 false), (345, .fixed 415 true), (5293, .fixed 111 true)]

def nineOuterRepairCase138_2 : NineOuterCase nineOuterRepairShape138 where
  d := 415
  a := (some 111)
  proof := .leaf nineOuterRepairLP138_2 (lpPass_from_nineFast nineOuterRepairShape138 (shapeKnown 9 nineOuterRepairShape138)
    (outerFixed nineOuterRepairShape138 415 (some 111)) nineOuterRepairLP138_2 nineOuterRepairMask138 nineOuterRepairMask138OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP138_3 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (9, .score 5), (9, .score 6), (21, .score 7), (33, .union 35 25), (112, .union 35 28),
  (73, .union 37 26), (21, .union 56 39), (33, .union 60 25), (33, .union 60 58), (33, .union 73 7),
  (33, .union 73 26), (100, .union 73 38), (33, .union 74 28), (47, .union 74 37), (20, .union 75 39),
  (67, .union 81 38), (45, .union 81 58), (15, .union 81 76), (47, .union 82 37), (21, .union 83 60),
  (48, .union 83 76), (33, .union 85 82), (112, .union 88 7), (18, .union 88 29), (46, .union 90 85),
  (21, .union 92 35), (64, .union 104 27), (14, .union 105 26), (3, .union 105 60), (11, .union 105 85),
  (45, .union 105 90), (35, .union 105 92), (52, .union 106 30), (3, .union 108 25), (47, .union 112 39),
  (28, .union 112 77), (45, .union 113 29), (12, .union 113 30), (115, .union 114 108), (71, .union 116 75),
  (6, .union 116 83), (41, .union 116 89), (3, .union 120 39), (28, .union 385 76), (139, .union 385 84),
  (23, .union 386 56), (76, .union 386 76), (40, .union 386 81), (28, .union 386 84), (39, .union 387 82),
  (16, .union 387 83), (36, .union 387 88), (48, .union 388 82), (119, .union 388 104), (17, .union 389 56),
  (63, .union 389 77), (11, .union 389 105), (91, .union 390 78), (91, .union 408 120), (76, .union 416 25),
  (26, .union 416 26), (86, .union 416 74), (91, .union 417 57), (27, .union 417 113), (105, .union 418 56),
  (13, .union 418 58), (5, .union 420 104), (113, .union 420 112), (145, .union 423 11), (145, .union 423 13),
  (145, .union 423 14), (64, .union 423 15), (145, .union 423 19), (145, .union 423 21), (145, .union 423 22),
  (64, .union 423 23), (167, .union 423 41), (167, .union 423 42), (91, .union 423 43), (167, .union 423 44),
  (91, .union 423 45), (91, .union 423 46), (167, .union 423 49), (167, .union 423 50), (91, .union 423 51),
  (167, .union 423 52), (91, .union 423 53), (91, .union 423 54), (167, .union 423 67), (167, .union 423 69),
  (167, .union 423 70), (91, .union 423 71), (188, .union 423 97), (188, .union 423 98), (118, .union 423 99),
  (188, .union 423 100), (118, .union 423 101), (118, .union 423 102), (167, .union 423 392), (91, .union 423 393),
  (91, .union 423 394), (91, .union 423 396), (167, .union 423 400), (91, .union 423 401), (91, .union 423 402),
  (91, .union 423 404), (118, .union 424 423), (118, .union 432 423), (188, .union 448 423), (118, .union 449 423),
  (118, .union 450 423), (118, .union 452 423), (50, .union 456 89), (35, .union 456 92), (33, .union 456 106),
  (91, .union 464 86), (3, .union 464 114), (24, .union 464 120), (145, .union 480 423), (33, .union 481 423),
  (33, .union 482 423), (33, .union 484 423), (33, .union 488 113), (33, .union 496 106), (900, .known 511),
  (594, .known 510), (594, .known 509), (594, .known 507), (594, .known 503), (594, .known 495),
  (645, .known 479), (645, .known 447), (427, .fixed 415 true), (1448, .fixed 431 false), (1448, .fixed 439 false),
  (1961, .fixed 487 false), (6124, .fixed 423 true)]

def nineOuterRepairCase138_3 : NineOuterCase nineOuterRepairShape138 where
  d := 415
  a := (some 423)
  proof := .leaf nineOuterRepairLP138_3 (lpPass_from_nineFast nineOuterRepairShape138 (shapeKnown 9 nineOuterRepairShape138)
    (outerFixed nineOuterRepairShape138 415 (some 423)) nineOuterRepairLP138_3 nineOuterRepairMask138 nineOuterRepairMask138OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP138_4 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (9, .score 5), (9, .score 6), (21, .score 7), (64, .union 30 15), (33, .union 35 13),
  (133, .union 35 28), (33, .union 44 26), (33, .union 52 23), (15, .union 52 45), (42, .union 57 46),
  (33, .union 58 25), (31, .union 58 45), (2, .union 60 13), (33, .union 67 13), (33, .union 67 25),
  (100, .union 67 56), (3, .union 76 22), (30, .union 76 26), (30, .union 77 23), (61, .union 78 25),
  (33, .union 84 13), (27, .union 84 58), (33, .union 85 22), (42, .union 89 44), (49, .union 89 46),
  (67, .union 90 60), (97, .union 97 14), (44, .union 98 13), (64, .union 98 29), (23, .union 98 60),
  (58, .union 98 85), (26, .union 99 45), (68, .union 99 54), (24, .union 99 90), (83, .union 108 53),
  (17, .union 116 25), (48, .union 116 26), (19, .union 116 45), (6, .union 120 53), (2, .union 120 78),
  (133, .union 385 76), (33, .union 385 84), (167, .union 386 88), (64, .union 387 27), (27, .union 387 77),
  (91, .union 396 92), (33, .union 404 22), (33, .union 404 116), (91, .union 408 97), (48, .union 416 14),
  (125, .union 416 21), (12, .union 416 28), (2, .union 416 84), (2, .union 417 53), (67, .union 417 56),
  (49, .union 417 57), (23, .union 418 54), (71, .union 418 84), (24, .union 418 404), (20, .union 448 21),
  (76, .union 448 22), (92, .union 448 44), (85, .union 449 52), (33, .union 449 77), (27, .union 450 78),
  (91, .union 450 86), (36, .union 480 108), (110, .union 480 120), (33, .union 481 52), (33, .union 482 26),
  (145, .union 483 7), (145, .union 483 11), (145, .union 483 19), (167, .union 483 37), (167, .union 483 38),
  (91, .union 483 39), (167, .union 483 41), (167, .union 483 42), (91, .union 483 43), (167, .union 483 49),
  (167, .union 483 50), (91, .union 483 51), (167, .union 483 69), (167, .union 483 70), (91, .union 483 71),
  (167, .union 483 73), (167, .union 483 74), (91, .union 483 75), (167, .union 483 81), (167, .union 483 82),
  (91, .union 483 83), (188, .union 483 100), (118, .union 483 101), (118, .union 483 102), (188, .union 483 104),
  (118, .union 483 105), (118, .union 483 106), (188, .union 483 112), (118, .union 483 113), (118, .union 483 114),
  (167, .union 483 388), (91, .union 483 389), (91, .union 483 390), (167, .union 483 392), (91, .union 483 393),
  (91, .union 483 394), (167, .union 483 400), (91, .union 483 401), (91, .union 483 402), (118, .union 483 420),
  (118, .union 483 424), (118, .union 483 432), (118, .union 483 452), (118, .union 483 456), (118, .union 483 464),
  (33, .union 484 483), (33, .union 488 483), (33, .union 496 483), (900, .known 511), (594, .known 510),
  (594, .known 509), (594, .known 507), (594, .known 503), (594, .known 495), (645, .known 479),
  (645, .known 447), (427, .fixed 415 true), (1700, .fixed 487 false), (1700, .fixed 491 false), (1700, .fixed 499 false),
  (6236, .fixed 483 true)]

def nineOuterRepairCase138_4 : NineOuterCase nineOuterRepairShape138 where
  d := 415
  a := (some 483)
  proof := .leaf nineOuterRepairLP138_4 (lpPass_from_nineFast nineOuterRepairShape138 (shapeKnown 9 nineOuterRepairShape138)
    (outerFixed nineOuterRepairShape138 415 (some 483)) nineOuterRepairLP138_4 nineOuterRepairMask138 nineOuterRepairMask138OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
