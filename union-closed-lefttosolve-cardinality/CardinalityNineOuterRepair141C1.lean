import CardinalityNineOuterRepair141Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP141_6 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (13, .score 3), (13, .score 4),
  (7, .score 5), (30, .score 8), (59, .union 19 13), (13, .union 30 15), (22, .union 30 25),
  (27, .union 35 27), (27, .union 37 19), (24, .union 41 15), (3, .union 42 37), (27, .union 49 28),
  (27, .union 50 44), (224, .union 67 63), (224, .union 69 63), (224, .union 70 63), (160, .union 71 63),
  (224, .union 73 63), (224, .union 74 63), (160, .union 75 63), (224, .union 76 63), (160, .union 77 63),
  (160, .union 78 63), (224, .union 81 63), (77, .union 82 13), (42, .union 82 41), (21, .union 82 45),
  (31, .union 82 46), (160, .union 83 63), (224, .union 84 63), (160, .union 85 63), (160, .union 86 63),
  (224, .union 88 63), (160, .union 89 63), (160, .union 90 63), (160, .union 92 63), (265, .union 97 63),
  (265, .union 98 63), (213, .union 99 63), (265, .union 100 63), (213, .union 101 63), (213, .union 102 63),
  (111, .union 103 56), (265, .union 104 63), (213, .union 105 63), (213, .union 106 63), (213, .union 108 63),
  (26, .union 109 35), (22, .union 109 56), (63, .union 109 58), (111, .union 110 49), (265, .union 112 63),
  (213, .union 113 63), (213, .union 114 63), (41, .union 115 44), (70, .union 115 60), (213, .union 116 63),
  (12, .union 117 30), (38, .union 117 43), (42, .union 117 54), (19, .union 117 107), (213, .union 120 63),
  (111, .union 121 118), (26, .union 122 21), (46, .union 122 29), (28, .union 122 53), (11, .union 122 60),
  (19, .union 124 53), (92, .union 124 107), (442, .union 259 63), (11, .union 261 63), (11, .union 262 63),
  (11, .union 265 63), (11, .union 266 63), (11, .union 268 63), (11, .union 273 63), (11, .union 274 63),
  (11, .union 276 63), (11, .union 280 63), (53, .union 289 63), (53, .union 290 63), (53, .union 292 63),
  (53, .union 296 82), (9, .union 304 19), (44, .union 304 56), (30, .union 321 11), (69, .union 321 46),
  (99, .union 322 22), (99, .union 324 41), (99, .union 328 50), (80, .union 336 11), (19, .union 336 27),
  (10, .union 352 11), (46, .union 352 23), (84, .union 352 42), (54, .union 353 51), (54, .union 354 43),
  (10, .union 356 15), (25, .union 356 45), (19, .union 356 60), (54, .union 360 57), (46, .union 368 51),
  (7, .union 368 57), (36, .union 385 22), (18, .union 385 49), (6, .union 385 50), (39, .union 385 57),
  (99, .union 386 26), (15, .union 388 35), (84, .union 388 37), (99, .union 392 7), (62, .union 400 37),
  (37, .union 400 58), (84, .union 416 38), (31, .union 416 42), (26, .union 416 52), (54, .union 417 39),
  (46, .union 418 39), (7, .union 418 50), (54, .union 420 45), (54, .union 424 42), (54, .union 432 52),
  (36, .union 448 7), (135, .union 448 14), (16, .union 448 52), (113, .union 449 25), (12, .union 450 41),
  (20, .union 450 49), (81, .union 450 52), (109, .union 452 21), (4, .union 452 54), (108, .union 456 28),
  (6, .union 456 42), (36, .union 464 26), (25, .union 464 50), (53, .union 464 53), (109, .union 480 35),
  (58, .union 480 38), (14, .union 481 11), (40, .union 481 19), (34, .union 482 38), (8, .union 482 43),
  (12, .union 482 50), (54, .union 484 44), (54, .union 488 44), (54, .union 496 54), (900, .known 511),
  (586, .known 510), (586, .known 509), (586, .known 507), (586, .known 503), (586, .known 495),
  (687, .known 479), (800, .known 447), (800, .known 383), (7617, .fixed 127 false), (600, .fixed 415 true),
  (7976, .fixed 63 true)]

def nineOuterRepairCase141_6 : NineOuterCase nineOuterRepairShape141 where
  d := 415
  a := (some 63)
  proof := .leaf nineOuterRepairLP141_6 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 415 (some 63)) nineOuterRepairLP141_6 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_7 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (13, .score 3), (12, .score 5),
  (6, .score 6), (29, .score 8), (51, .union 37 14), (59, .union 42 7), (33, .union 69 39),
  (24, .union 73 31), (44, .union 73 70), (33, .union 77 41), (35, .union 77 61), (35, .union 78 62),
  (33, .union 104 102), (19, .union 105 55), (35, .union 105 59), (33, .union 105 98), (16, .union 106 55),
  (217, .union 111 19), (217, .union 111 21), (217, .union 111 22), (146, .union 111 23), (217, .union 111 25),
  (217, .union 111 26), (146, .union 111 27), (217, .union 111 28), (146, .union 111 29), (146, .union 111 30),
  (224, .union 111 49), (224, .union 111 50), (155, .union 111 51), (224, .union 111 52), (155, .union 111 53),
  (155, .union 111 54), (224, .union 111 56), (155, .union 111 57), (155, .union 111 58), (155, .union 111 60),
  (265, .union 111 81), (265, .union 111 82), (209, .union 111 83), (265, .union 111 84), (209, .union 111 85),
  (209, .union 111 86), (265, .union 111 88), (209, .union 111 89), (209, .union 111 90), (209, .union 111 92),
  (272, .union 112 111), (218, .union 113 111), (218, .union 114 111), (28, .union 115 15), (48, .union 115 102),
  (13, .union 115 105), (21, .union 115 108), (218, .union 116 111), (111, .union 117 111), (111, .union 118 111),
  (218, .union 120 111), (111, .union 121 111), (111, .union 122 111), (111, .union 124 111), (266, .union 259 111),
  (11, .union 261 111), (11, .union 262 111), (11, .union 265 111), (11, .union 266 111), (11, .union 268 111),
  (24, .union 273 13), (79, .union 273 67), (103, .union 274 97), (28, .union 276 97), (75, .union 276 98),
  (74, .union 280 14), (28, .union 280 35), (18, .union 289 111), (18, .union 290 111), (18, .union 292 111),
  (18, .union 296 111), (25, .union 304 69), (26, .union 304 70), (58, .union 304 73), (9, .union 306 102),
  (9, .union 308 305), (9, .union 312 104), (60, .union 321 111), (60, .union 322 111), (60, .union 324 111),
  (60, .union 328 111), (125, .union 336 11), (26, .union 336 37), (62, .union 337 101), (23, .union 338 74),
  (39, .union 338 97), (34, .union 340 70), (29, .union 340 98), (4, .union 344 70), (59, .union 344 104),
  (67, .union 352 111), (72, .union 368 99), (77, .union 385 13), (26, .union 385 100), (24, .union 386 13),
  (79, .union 386 67), (99, .union 388 41), (4, .union 388 69), (55, .union 392 37), (48, .union 392 74),
  (132, .union 400 38), (39, .union 400 42), (23, .union 400 106), (34, .union 401 42), (84, .union 401 76),
  (28, .union 402 43), (14, .union 402 44), (28, .union 402 46), (16, .union 402 67), (31, .union 402 100),
  (118, .union 404 44), (102, .union 408 74), (16, .union 408 108), (20, .union 416 69), (90, .union 416 76),
  (5, .union 417 39), (5, .union 417 75), (9, .union 418 106), (9, .union 420 46), (9, .union 424 43),
  (27, .union 432 35), (38, .union 432 45), (62, .union 432 104), (66, .union 448 7), (56, .union 448 78),
  (29, .union 448 101), (39, .union 449 71), (23, .union 449 77), (52, .union 450 71), (11, .union 450 97),
  (10, .union 452 102), (53, .union 452 108), (52, .union 456 106), (10, .union 456 108), (91, .union 464 69),
  (89, .union 464 100), (48, .union 465 73), (18, .union 465 104), (21, .union 466 75), (44, .union 466 98),
  (65, .union 468 70), (65, .union 472 75), (28, .union 480 99), (35, .union 480 100), (9, .union 480 101),
  (76, .union 496 35), (900, .known 511), (577, .known 510), (577, .known 509), (577, .known 507),
  (577, .known 503), (800, .known 495), (594, .known 479), (695, .known 447), (800, .known 383),
  (7550, .fixed 127 false), (426, .fixed 415 true), (8644, .fixed 111 true)]

def nineOuterRepairCase141_7 : NineOuterCase nineOuterRepairShape141 where
  d := 415
  a := (some 111)
  proof := .leaf nineOuterRepairLP141_7 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 415 (some 111)) nineOuterRepairLP141_7 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_8 : ShapeLPCombo 9 := [
  (11, .score 0), (10, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (10, .score 5), (10, .score 6), (24, .score 8), (25, .union 81 14), (100, .union 81 42),
  (44, .union 81 44), (21, .union 82 37), (112, .union 82 44), (66, .union 83 15), (29, .union 83 43),
  (3, .union 83 44), (2, .union 83 45), (66, .union 84 11), (1, .union 84 14), (20, .union 84 42),
  (30, .union 85 46), (94, .union 86 41), (112, .union 88 39), (35, .union 89 37), (10, .union 90 44),
  (12, .union 92 13), (82, .union 92 43), (1, .union 109 42), (12, .union 110 45), (121, .union 112 7),
  (13, .union 115 14), (1, .union 117 14), (11, .union 118 45), (35, .union 120 15), (76, .union 120 45),
  (1, .union 121 118), (12, .union 122 83), (12, .union 259 7), (12, .union 259 11), (59, .union 259 13),
  (74, .union 261 38), (81, .union 262 46), (21, .union 265 13), (53, .union 265 14), (12, .union 266 14),
  (12, .union 266 35), (57, .union 266 38), (73, .union 268 37), (46, .union 289 38), (37, .union 289 42),
  (18, .union 290 37), (70, .union 290 84), (76, .union 292 41), (6, .union 292 112), (50, .union 296 88),
  (31, .union 296 112), (2, .union 296 290), (169, .union 303 19), (162, .union 303 21), (169, .union 303 22),
  (101, .union 303 23), (162, .union 303 25), (169, .union 303 26), (101, .union 303 27), (161, .union 303 28),
  (91, .union 303 29), (100, .union 303 30), (170, .union 303 49), (177, .union 303 50), (112, .union 303 51),
  (169, .union 303 52), (102, .union 303 53), (111, .union 303 54), (169, .union 303 56), (102, .union 303 57),
  (111, .union 303 58), (101, .union 303 60), (178, .union 303 67), (170, .union 303 69), (177, .union 303 70),
  (112, .union 303 71), (170, .union 303 73), (177, .union 303 74), (112, .union 303 75), (169, .union 303 76),
  (102, .union 303 77), (111, .union 303 78), (178, .union 303 97), (185, .union 303 98), (122, .union 303 99),
  (178, .union 303 100), (112, .union 303 101), (121, .union 303 102), (13, .union 303 103), (178, .union 303 104),
  (112, .union 303 105), (121, .union 303 106), (13, .union 303 107), (112, .union 303 108), (74, .union 303 273),
  (81, .union 303 274), (73, .union 303 276), (73, .union 303 280), (82, .union 304 303), (82, .union 321 303),
  (90, .union 322 303), (82, .union 324 303), (82, .union 328 303), (37, .union 336 7), (23, .union 336 37),
  (2, .union 336 82), (12, .union 336 84), (8, .union 336 88), (1, .union 336 112), (90, .union 352 303),
  (9, .union 354 303), (154, .union 385 303), (161, .union 386 303), (91, .union 387 303), (153, .union 388 303),
  (81, .union 389 303), (90, .union 390 303), (153, .union 392 303), (81, .union 393 303), (90, .union 394 303),
  (80, .union 396 303), (92, .union 400 11), (57, .union 400 14), (4, .union 400 82), (81, .union 401 113),
  (17, .union 402 86), (63, .union 402 114), (80, .union 404 116), (10, .union 408 35), (67, .union 408 89),
  (4, .union 408 92), (162, .union 416 303), (92, .union 417 303), (101, .union 418 303), (91, .union 420 303),
  (91, .union 424 303), (6, .union 448 14), (156, .union 448 35), (72, .union 449 85), (20, .union 449 112),
  (101, .union 450 90), (31, .union 452 116), (60, .union 452 432), (38, .union 456 82), (10, .union 456 402),
  (31, .union 456 432), (69, .union 464 13), (18, .union 464 42), (3, .union 464 92), (31, .union 480 113),
  (58, .union 480 114), (12, .union 480 456), (900, .known 511), (608, .known 510), (625, .known 509),
  (606, .known 507), (606, .known 503), (606, .known 495), (627, .known 479), (627, .known 447),
  (800, .known 383), (41, .fixed 127 false), (2542, .fixed 319 false), (2828, .fixed 367 false), (394, .fixed 415 true),
  (1294, .fixed 431 false), (8437, .fixed 303 true)]

def nineOuterRepairCase141_8 : NineOuterCase nineOuterRepairShape141 where
  d := 415
  a := (some 303)
  proof := .leaf nineOuterRepairLP141_8 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 415 (some 303)) nineOuterRepairLP141_8 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_9 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (10, .score 5), (10, .score 6), (24, .score 8), (11, .union 30 29), (76, .union 35 28),
  (78, .union 38 29), (57, .union 67 28), (83, .union 67 56), (83, .union 69 26), (91, .union 69 56),
  (54, .union 71 60), (14, .union 88 7), (59, .union 88 39), (98, .union 92 35), (34, .union 99 28),
  (7, .union 99 30), (47, .union 99 88), (31, .union 100 57), (18, .union 100 89), (109, .union 101 58),
  (9, .union 101 90), (29, .union 102 25), (55, .union 102 60), (11, .union 102 92), (11, .union 103 29),
  (11, .union 117 71), (74, .union 120 38), (11, .union 121 98), (11, .union 122 71), (11, .union 124 107),
  (56, .union 259 25), (19, .union 259 37), (74, .union 261 97), (75, .union 262 37), (31, .union 280 99),
  (44, .union 280 120), (52, .union 289 98), (21, .union 289 100), (82, .union 290 97), (51, .union 292 39),
  (9, .union 292 289), (82, .union 321 25), (18, .union 322 26), (9, .union 322 67), (55, .union 322 88),
  (38, .union 324 37), (22, .union 324 38), (66, .union 352 26), (23, .union 352 102), (167, .union 359 11),
  (167, .union 359 13), (167, .union 359 14), (100, .union 359 15), (167, .union 359 19), (167, .union 359 21),
  (167, .union 359 22), (100, .union 359 23), (174, .union 359 41), (174, .union 359 42), (109, .union 359 43),
  (174, .union 359 44), (109, .union 359 45), (109, .union 359 46), (174, .union 359 49), (174, .union 359 50),
  (109, .union 359 51), (174, .union 359 52), (109, .union 359 53), (109, .union 359 54), (174, .union 359 73),
  (174, .union 359 74), (109, .union 359 75), (174, .union 359 76), (109, .union 359 77), (109, .union 359 78),
  (174, .union 359 81), (174, .union 359 82), (109, .union 359 83), (174, .union 359 84), (109, .union 359 85),
  (109, .union 359 86), (181, .union 359 104), (118, .union 359 105), (118, .union 359 106), (118, .union 359 108),
  (11, .union 359 109), (11, .union 359 110), (181, .union 359 112), (118, .union 359 113), (118, .union 359 114),
  (11, .union 359 115), (118, .union 359 116), (11, .union 359 118), (75, .union 359 265), (75, .union 359 266),
  (75, .union 359 268), (75, .union 359 273), (75, .union 359 274), (75, .union 359 276), (82, .union 359 296),
  (82, .union 359 304), (82, .union 359 328), (82, .union 359 336), (153, .union 385 359), (153, .union 386 359),
  (82, .union 387 359), (153, .union 388 359), (82, .union 389 359), (82, .union 390 359), (45, .union 392 7),
  (71, .union 392 70), (33, .union 392 71), (4, .union 392 100), (82, .union 393 27), (18, .union 394 27),
  (64, .union 394 30), (25, .union 396 97), (57, .union 396 100), (108, .union 400 7), (22, .union 400 292),
  (22, .union 400 324), (48, .union 401 57), (12, .union 402 70), (36, .union 402 98), (33, .union 402 401),
  (82, .union 404 98), (18, .union 408 30), (29, .union 408 57), (34, .union 408 90), (160, .union 416 359),
  (91, .union 417 359), (91, .union 418 359), (91, .union 420 359), (91, .union 424 70), (42, .union 432 37),
  (49, .union 432 100), (160, .union 448 359), (91, .union 449 359), (91, .union 450 359), (91, .union 452 359),
  (91, .union 456 89), (25, .union 464 67), (66, .union 464 90), (100, .union 480 359), (900, .known 511),
  (611, .known 510), (611, .known 509), (611, .known 507), (611, .known 503), (611, .known 495),
  (628, .known 479), (628, .known 447), (800, .known 383), (95, .fixed 127 false), (2709, .fixed 367 false),
  (2709, .fixed 375 false), (397, .fixed 415 true), (1301, .fixed 487 false), (8464, .fixed 359 true)]

def nineOuterRepairCase141_9 : NineOuterCase nineOuterRepairShape141 where
  d := 415
  a := (some 359)
  proof := .leaf nineOuterRepairLP141_9 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 415 (some 359)) nineOuterRepairLP141_9 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_10 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (10, .score 5), (11, .score 6), (23, .score 8), (10, .union 28 27), (74, .union 35 28),
  (28, .union 37 26), (51, .union 38 25), (19, .union 73 38), (135, .union 74 37), (1, .union 74 57),
  (100, .union 75 56), (11, .union 76 26), (11, .union 77 74), (100, .union 78 57), (28, .union 81 38),
  (83, .union 81 39), (11, .union 81 74), (17, .union 82 39), (20, .union 84 58), (89, .union 85 58),
  (11, .union 85 83), (137, .union 88 7), (9, .union 89 39), (11, .union 89 84), (9, .union 90 60),
  (62, .union 92 35), (8, .union 92 57), (30, .union 92 83), (12, .union 105 30), (85, .union 105 60),
  (80, .union 106 29), (9, .union 106 86), (19, .union 106 89), (60, .union 108 89), (20, .union 114 29),
  (40, .union 116 30), (25, .union 116 83), (76, .union 120 38), (34, .union 120 83), (9, .union 259 7),
  (38, .union 259 26), (12, .union 259 28), (13, .union 259 108), (9, .union 259 113), (82, .union 261 84),
  (38, .union 262 35), (44, .union 262 116), (69, .union 280 104), (13, .union 280 105), (44, .union 289 84),
  (16, .union 289 104), (29, .union 289 112), (89, .union 290 112), (89, .union 292 104), (73, .union 328 25),
  (9, .union 328 74), (21, .union 336 7), (43, .union 336 25), (9, .union 336 81), (9, .union 336 84),
  (90, .union 385 26), (70, .union 385 28), (72, .union 386 56), (59, .union 386 73), (22, .union 386 82),
  (7, .union 386 112), (90, .union 387 27), (1, .union 387 106), (11, .union 388 37), (89, .union 388 73),
  (22, .union 388 76), (37, .union 388 82), (2, .union 389 76), (89, .union 389 77), (49, .union 390 30),
  (1, .union 390 82), (30, .union 390 88), (2, .union 408 56), (89, .union 408 82), (131, .union 416 76),
  (35, .union 416 81), (100, .union 417 113), (89, .union 418 114), (11, .union 418 390), (15, .union 420 60),
  (35, .union 420 108), (49, .union 420 112), (167, .union 423 11), (167, .union 423 13), (167, .union 423 14),
  (100, .union 423 15), (167, .union 423 19), (167, .union 423 21), (167, .union 423 22), (100, .union 423 23),
  (174, .union 423 41), (174, .union 423 42), (109, .union 423 43), (174, .union 423 44), (109, .union 423 45),
  (109, .union 423 46), (174, .union 423 49), (174, .union 423 50), (109, .union 423 51), (174, .union 423 52),
  (109, .union 423 53), (109, .union 423 54), (167, .union 423 67), (167, .union 423 69), (167, .union 423 70),
  (100, .union 423 71), (174, .union 423 97), (174, .union 423 98), (109, .union 423 99), (174, .union 423 100),
  (109, .union 423 101), (109, .union 423 102), (82, .union 423 265), (82, .union 423 266), (82, .union 423 268),
  (82, .union 423 273), (82, .union 423 274), (82, .union 423 276), (89, .union 423 296), (89, .union 423 304),
  (82, .union 423 321), (82, .union 423 322), (82, .union 423 324), (89, .union 423 352), (160, .union 423 392),
  (91, .union 423 393), (91, .union 423 394), (91, .union 423 396), (160, .union 423 400), (91, .union 423 401),
  (91, .union 423 402), (91, .union 423 404), (100, .union 424 423), (100, .union 432 423), (160, .union 448 423),
  (91, .union 449 423), (91, .union 450 423), (91, .union 452 423), (91, .union 456 90), (91, .union 464 86),
  (100, .union 480 423), (900, .known 511), (611, .known 510), (611, .known 509), (611, .known 507),
  (611, .known 503), (611, .known 495), (628, .known 479), (611, .known 447), (800, .known 383),
  (20, .fixed 127 false), (382, .fixed 415 true), (1948, .fixed 431 false), (1948, .fixed 439 false), (1948, .fixed 487 false),
  (7112, .fixed 423 true)]

def nineOuterRepairCase141_10 : NineOuterCase nineOuterRepairShape141 where
  d := 415
  a := (some 423)
  proof := .leaf nineOuterRepairLP141_10 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 415 (some 423)) nineOuterRepairLP141_10 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_11 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (10, .score 5), (11, .score 6), (23, .score 8), (11, .union 30 25), (91, .union 35 28),
  (61, .union 44 23), (102, .union 67 44), (11, .union 76 15), (11, .union 76 21), (31, .union 76 35),
  (20, .union 78 21), (38, .union 84 35), (11, .union 84 67), (100, .union 85 46), (69, .union 88 15),
  (11, .union 88 22), (13, .union 88 35), (11, .union 89 26), (22, .union 89 30), (67, .union 89 58),
  (100, .union 90 53), (2, .union 92 23), (44, .union 92 57), (54, .union 92 67), (96, .union 97 22),
  (67, .union 97 30), (76, .union 98 28), (98, .union 98 29), (2, .union 99 29), (1, .union 99 44),
  (19, .union 99 52), (42, .union 99 58), (14, .union 99 60), (20, .union 108 15), (109, .union 116 45),
  (78, .union 120 54), (31, .union 120 99), (9, .union 259 53), (73, .union 259 60), (9, .union 268 14),
  (56, .union 268 21), (17, .union 268 86), (73, .union 276 26), (9, .union 276 84), (9, .union 280 25),
  (9, .union 280 26), (9, .union 280 46), (55, .union 280 84), (74, .union 289 26), (15, .union 289 52),
  (89, .union 290 52), (23, .union 321 56), (59, .union 321 88), (71, .union 322 14), (89, .union 352 77),
  (22, .union 385 13), (87, .union 385 14), (51, .union 385 52), (80, .union 386 21), (80, .union 386 25),
  (38, .union 387 23), (53, .union 387 27), (22, .union 396 76), (54, .union 396 84), (15, .union 396 88),
  (83, .union 404 86), (47, .union 408 27), (24, .union 408 57), (20, .union 408 60), (144, .union 416 13),
  (8, .union 416 25), (11, .union 416 44), (3, .union 416 60), (60, .union 417 22), (40, .union 417 57),
  (49, .union 418 25), (31, .union 418 54), (11, .union 418 322), (8, .union 418 404), (9, .union 448 25),
  (151, .union 448 56), (91, .union 449 76), (11, .union 450 77), (80, .union 450 78), (11, .union 480 97),
  (89, .union 480 108), (167, .union 483 7), (167, .union 483 11), (167, .union 483 19), (174, .union 483 37),
  (174, .union 483 38), (109, .union 483 39), (174, .union 483 41), (174, .union 483 42), (109, .union 483 43),
  (174, .union 483 49), (174, .union 483 50), (109, .union 483 51), (167, .union 483 69), (167, .union 483 70),
  (100, .union 483 71), (167, .union 483 73), (167, .union 483 74), (100, .union 483 75), (167, .union 483 81),
  (167, .union 483 82), (100, .union 483 83), (174, .union 483 100), (109, .union 483 101), (109, .union 483 102),
  (174, .union 483 104), (109, .union 483 105), (109, .union 483 106), (174, .union 483 112), (109, .union 483 113),
  (109, .union 483 114), (82, .union 483 261), (82, .union 483 262), (82, .union 483 265), (82, .union 483 266),
  (82, .union 483 273), (82, .union 483 274), (89, .union 483 292), (89, .union 483 296), (89, .union 483 304),
  (82, .union 483 324), (82, .union 483 328), (82, .union 483 336), (160, .union 483 388), (91, .union 483 389),
  (91, .union 483 390), (160, .union 483 392), (91, .union 483 393), (91, .union 483 394), (160, .union 483 400),
  (91, .union 483 401), (91, .union 483 402), (100, .union 483 420), (100, .union 483 424), (100, .union 483 432),
  (91, .union 483 452), (91, .union 483 456), (91, .union 483 464), (900, .known 511), (611, .known 510),
  (611, .known 509), (611, .known 507), (611, .known 503), (611, .known 495), (628, .known 479),
  (611, .known 447), (800, .known 383), (29, .fixed 127 false), (382, .fixed 415 true), (1948, .fixed 487 false),
  (1948, .fixed 491 false), (1948, .fixed 499 false), (7112, .fixed 483 true)]

def nineOuterRepairCase141_11 : NineOuterCase nineOuterRepairShape141 where
  d := 415
  a := (some 483)
  proof := .leaf nineOuterRepairLP141_11 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 415 (some 483)) nineOuterRepairLP141_11 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
