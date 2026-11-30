import CardinalityNineOuterRepair141Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP141_0 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (12, .score 5), (10, .score 6), (19, .score 8), (54, .union 29 27), (101, .union 259 13),
  (29, .union 261 11), (53, .union 261 19), (19, .union 261 112), (77, .union 262 26), (25, .union 262 104),
  (9, .union 263 97), (74, .union 265 26), (28, .union 265 97), (57, .union 266 19), (36, .union 266 98),
  (8, .union 266 100), (9, .union 267 106), (101, .union 268 21), (9, .union 269 97), (9, .union 270 97),
  (72, .union 273 22), (29, .union 273 28), (101, .union 274 104), (9, .union 275 100), (101, .union 276 98),
  (9, .union 277 98), (5, .union 278 23), (4, .union 278 97), (101, .union 280 97), (9, .union 281 98),
  (9, .union 282 28), (9, .union 284 98), (150, .union 287 35), (150, .union 287 37), (150, .union 287 38),
  (72, .union 287 39), (150, .union 287 41), (150, .union 287 42), (72, .union 287 43), (150, .union 287 44),
  (72, .union 287 45), (72, .union 287 46), (150, .union 287 49), (150, .union 287 50), (72, .union 287 51),
  (150, .union 287 52), (72, .union 287 53), (72, .union 287 54), (150, .union 287 56), (72, .union 287 57),
  (72, .union 287 58), (72, .union 287 60), (165, .union 287 67), (165, .union 287 69), (165, .union 287 70),
  (91, .union 287 71), (165, .union 287 73), (165, .union 287 74), (91, .union 287 75), (165, .union 287 76),
  (91, .union 287 77), (91, .union 287 78), (165, .union 287 81), (165, .union 287 82), (91, .union 287 83),
  (165, .union 287 84), (91, .union 287 85), (91, .union 287 86), (165, .union 287 88), (91, .union 287 89),
  (91, .union 287 90), (91, .union 287 92), (101, .union 289 287), (101, .union 290 287), (9, .union 291 287),
  (101, .union 292 287), (9, .union 293 287), (9, .union 294 287), (101, .union 296 287), (9, .union 297 287),
  (9, .union 298 287), (9, .union 300 287), (101, .union 304 287), (9, .union 305 287), (9, .union 306 287),
  (9, .union 308 287), (9, .union 312 287), (116, .union 321 287), (116, .union 322 287), (28, .union 323 287),
  (116, .union 324 287), (28, .union 325 287), (28, .union 326 287), (116, .union 328 287), (28, .union 329 287),
  (28, .union 330 287), (28, .union 332 287), (116, .union 336 287), (28, .union 337 287), (28, .union 338 287),
  (28, .union 340 287), (28, .union 344 287), (44, .union 352 14), (72, .union 352 30), (20, .union 353 112),
  (8, .union 353 120), (28, .union 354 23), (28, .union 356 11), (28, .union 360 25), (28, .union 368 23),
  (185, .union 385 287), (185, .union 386 287), (116, .union 387 287), (185, .union 388 287), (116, .union 389 287),
  (116, .union 390 287), (185, .union 392 287), (116, .union 393 287), (116, .union 394 287), (116, .union 396 287),
  (185, .union 400 287), (116, .union 401 287), (116, .union 402 287), (116, .union 404 287), (116, .union 408 287),
  (150, .union 416 7), (34, .union 416 14), (25, .union 417 99), (91, .union 417 101), (25, .union 418 25),
  (91, .union 418 114), (25, .union 420 11), (91, .union 420 116), (82, .union 424 106), (34, .union 424 120),
  (50, .union 432 25), (18, .union 432 104), (48, .union 432 120), (52, .union 448 14), (18, .union 448 27),
  (112, .union 448 28), (18, .union 448 29), (32, .union 449 22), (66, .union 449 99), (38, .union 449 112),
  (44, .union 450 13), (91, .union 450 102), (23, .union 451 100), (23, .union 452 11), (21, .union 452 104),
  (91, .union 452 108), (23, .union 453 100), (19, .union 454 14), (4, .union 454 112), (72, .union 456 15),
  (49, .union 456 21), (15, .union 456 100), (23, .union 457 112), (23, .union 458 100), (23, .union 460 112),
  (5, .union 464 13), (40, .union 464 19), (91, .union 464 113), (23, .union 465 100), (10, .union 466 23),
  (13, .union 466 112), (23, .union 468 22), (23, .union 472 22), (44, .union 480 11), (91, .union 480 105),
  (17, .union 481 100), (6, .union 481 112), (23, .union 482 100), (5, .union 484 97), (18, .union 484 112),
  (23, .union 488 25), (23, .union 496 25), (900, .known 511), (598, .known 510), (598, .known 509),
  (598, .known 507), (598, .known 503), (598, .known 495), (598, .known 479), (634, .known 447),
  (800, .known 383), (417, .fixed 127 true), (2266, .fixed 319 false), (2901, .fixed 351 false), (1710, .fixed 415 false),
  (8645, .fixed 287 true)]

def nineOuterRepairCase141_0 : NineOuterCase nineOuterRepairShape141 where
  d := 127
  a := (some 287)
  proof := .leaf nineOuterRepairLP141_0 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 127 (some 287)) nineOuterRepairLP141_0 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (12, .score 5), (11, .score 6), (21, .score 8), (23, .union 49 11), (21, .union 49 13),
  (112, .union 49 14), (31, .union 50 7), (10, .union 50 11), (10, .union 51 13), (2, .union 52 11),
  (12, .union 52 13), (33, .union 52 14), (70, .union 54 13), (15, .union 81 7), (17, .union 81 11),
  (1, .union 81 51), (24, .union 81 52), (26, .union 81 57), (83, .union 81 60), (17, .union 82 14),
  (23, .union 82 51), (24, .union 82 52), (85, .union 82 53), (18, .union 82 56), (15, .union 83 54),
  (83, .union 83 58), (77, .union 84 11), (17, .union 84 13), (15, .union 84 56), (57, .union 84 57),
  (20, .union 85 11), (78, .union 85 15), (32, .union 259 13), (67, .union 259 88), (98, .union 261 88),
  (98, .union 262 97), (11, .union 263 112), (62, .union 265 97), (35, .union 265 100), (97, .union 266 98),
  (9, .union 267 106), (83, .union 268 7), (14, .union 268 92), (9, .union 269 100), (9, .union 270 7),
  (29, .union 304 98), (63, .union 304 100), (2, .union 305 105), (2, .union 306 102), (2, .union 308 97),
  (18, .union 336 92), (53, .union 336 104), (31, .union 336 106), (6, .union 337 15), (9, .union 337 116),
  (15, .union 338 106), (15, .union 340 102), (13, .union 344 106), (40, .union 352 89), (58, .union 352 92),
  (9, .union 353 15), (9, .union 354 120), (9, .union 356 106), (7, .union 360 102), (7, .union 368 92),
  (115, .union 385 50), (61, .union 385 52), (1, .union 385 102), (34, .union 386 100), (108, .union 386 104),
  (35, .union 386 112), (51, .union 387 51), (61, .union 387 112), (123, .union 388 56), (29, .union 388 89),
  (25, .union 388 114), (1, .union 388 116), (75, .union 389 101), (38, .union 389 112), (98, .union 390 86),
  (14, .union 390 114), (36, .union 392 98), (59, .union 392 102), (81, .union 392 116), (21, .union 393 89),
  (89, .union 393 105), (97, .union 394 90), (14, .union 394 106), (91, .union 396 108), (20, .union 396 120),
  (162, .union 399 19), (162, .union 399 21), (162, .union 399 22), (93, .union 399 23), (161, .union 399 25),
  (161, .union 399 26), (91, .union 399 27), (161, .union 399 28), (91, .union 399 29), (91, .union 399 30),
  (158, .union 399 35), (158, .union 399 37), (158, .union 399 38), (87, .union 399 39), (156, .union 399 41),
  (156, .union 399 42), (85, .union 399 43), (156, .union 399 44), (85, .union 399 45), (85, .union 399 46),
  (168, .union 399 67), (168, .union 399 69), (168, .union 399 70), (100, .union 399 71), (166, .union 399 73),
  (166, .union 399 74), (98, .union 399 75), (166, .union 399 76), (98, .union 399 77), (98, .union 399 78),
  (97, .union 399 273), (97, .union 399 274), (9, .union 399 275), (97, .union 399 276), (9, .union 399 277),
  (9, .union 399 278), (96, .union 399 280), (7, .union 399 281), (7, .union 399 282), (7, .union 399 284),
  (93, .union 399 289), (93, .union 399 290), (3, .union 399 291), (93, .union 399 292), (3, .union 399 293),
  (3, .union 399 294), (91, .union 399 296), (2, .union 399 297), (2, .union 399 298), (2, .union 399 300),
  (103, .union 399 321), (103, .union 399 322), (17, .union 399 323), (103, .union 399 324), (17, .union 399 325),
  (17, .union 399 326), (102, .union 399 328), (15, .union 399 329), (15, .union 399 330), (15, .union 399 332),
  (176, .union 400 399), (111, .union 401 399), (111, .union 402 399), (111, .union 404 399), (109, .union 408 399),
  (172, .union 416 399), (105, .union 417 399), (105, .union 418 399), (105, .union 420 399), (103, .union 424 399),
  (91, .union 432 113), (12, .union 432 120), (182, .union 448 399), (118, .union 449 399), (118, .union 450 399),
  (9, .union 451 7), (118, .union 452 399), (9, .union 453 112), (9, .union 454 102), (116, .union 456 399),
  (7, .union 457 11), (7, .union 458 100), (7, .union 460 100), (16, .union 464 7), (52, .union 464 114),
  (48, .union 464 120), (7, .union 465 89), (7, .union 466 100), (7, .union 468 112), (5, .union 472 11),
  (93, .union 480 99), (18, .union 480 101), (900, .known 511), (608, .known 510), (608, .known 509),
  (608, .known 507), (605, .known 503), (605, .known 495), (594, .known 479), (619, .known 447),
  (800, .known 383), (392, .fixed 127 true), (2027, .fixed 415 false), (1888, .fixed 431 false), (2207, .fixed 463 false),
  (7353, .fixed 399 true)]

def nineOuterRepairCase141_1 : NineOuterCase nineOuterRepairShape141 where
  d := 127
  a := (some 399)
  proof := .leaf nineOuterRepairLP141_1 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 127 (some 399)) nineOuterRepairLP141_1 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_2 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (13, .score 3), (13, .score 4),
  (6, .score 6), (30, .score 8), (104, .union 19 13), (37, .union 69 62), (14, .union 71 61),
  (33, .union 74 55), (37, .union 76 59), (30, .union 76 67), (23, .union 77 61), (1, .union 82 30),
  (37, .union 82 47), (5, .union 82 55), (30, .union 86 81), (10, .union 88 83), (28, .union 88 86),
  (19, .union 89 82), (30, .union 92 81), (221, .union 95 35), (221, .union 95 37), (221, .union 95 38),
  (155, .union 95 39), (221, .union 95 41), (221, .union 95 42), (155, .union 95 43), (221, .union 95 44),
  (155, .union 95 45), (155, .union 95 46), (221, .union 95 49), (221, .union 95 50), (155, .union 95 51),
  (221, .union 95 52), (155, .union 95 53), (155, .union 95 54), (221, .union 95 56), (155, .union 95 57),
  (155, .union 95 58), (155, .union 95 60), (268, .union 97 95), (268, .union 98 95), (215, .union 99 95),
  (268, .union 100 95), (215, .union 101 95), (215, .union 102 95), (111, .union 103 95), (268, .union 104 95),
  (215, .union 105 95), (215, .union 106 95), (111, .union 107 95), (215, .union 108 95), (40, .union 109 15),
  (72, .union 109 82), (268, .union 112 95), (215, .union 113 95), (215, .union 114 95), (111, .union 115 110),
  (215, .union 116 95), (111, .union 117 95), (40, .union 118 23), (72, .union 118 73), (215, .union 120 95),
  (35, .union 121 22), (55, .union 121 70), (21, .union 121 84), (44, .union 122 25), (9, .union 122 30),
  (35, .union 122 84), (23, .union 122 85), (111, .union 124 95), (309, .union 259 95), (11, .union 261 95),
  (11, .union 262 95), (11, .union 265 95), (11, .union 266 95), (11, .union 268 95), (11, .union 273 95),
  (11, .union 274 95), (11, .union 276 95), (11, .union 280 95), (101, .union 289 21), (96, .union 290 22),
  (5, .union 290 74), (16, .union 292 26), (84, .union 292 74), (23, .union 296 74), (78, .union 296 76),
  (46, .union 304 81), (45, .union 304 82), (9, .union 304 84), (58, .union 321 95), (58, .union 322 95),
  (58, .union 324 95), (58, .union 328 95), (58, .union 336 95), (81, .union 352 7), (40, .union 352 29),
  (27, .union 352 84), (60, .union 353 75), (42, .union 354 86), (19, .union 354 90), (56, .union 356 78),
  (5, .union 356 85), (60, .union 360 92), (60, .union 368 90), (91, .union 385 11), (10, .union 385 92),
  (28, .union 386 13), (73, .union 386 14), (1, .union 388 7), (41, .union 388 11), (59, .union 388 14),
  (28, .union 392 19), (73, .union 392 81), (23, .union 400 84), (78, .union 400 88), (31, .union 416 21),
  (87, .union 416 25), (72, .union 416 85), (115, .union 417 26), (40, .union 418 27), (76, .union 418 28),
  (56, .union 420 28), (34, .union 420 67), (26, .union 420 69), (115, .union 424 67), (34, .union 432 69),
  (81, .union 432 89), (29, .union 448 30), (19, .union 448 69), (22, .union 448 70), (78, .union 448 73),
  (60, .union 449 77), (40, .union 450 75), (21, .union 450 90), (60, .union 452 71), (16, .union 456 77),
  (44, .union 456 78), (60, .union 464 83), (49, .union 480 7), (101, .union 480 70), (26, .union 480 71),
  (1, .union 481 84), (62, .union 481 88), (34, .union 482 76), (29, .union 482 83), (29, .union 484 73),
  (34, .union 484 74), (63, .union 488 69), (63, .union 496 84), (900, .known 511), (583, .known 510),
  (583, .known 509), (583, .known 507), (583, .known 503), (583, .known 495), (800, .known 479),
  (697, .known 447), (800, .known 383), (7966, .fixed 127 false), (609, .fixed 319 true), (8601, .fixed 95 true)]

def nineOuterRepairCase141_2 : NineOuterCase nineOuterRepairShape141 where
  d := 319
  a := (some 95)
  proof := .leaf nineOuterRepairLP141_2 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 319 (some 95)) nineOuterRepairLP141_2 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_3 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (10, .score 6), (23, .score 8), (167, .union 49 14), (11, .union 50 7),
  (16, .union 67 54), (70, .union 67 56), (103, .union 69 50), (8, .union 69 56), (89, .union 70 56),
  (137, .union 73 52), (77, .union 74 53), (9, .union 75 57), (22, .union 75 60), (100, .union 77 58),
  (100, .union 112 15), (34, .union 112 71), (18, .union 113 75), (60, .union 114 78), (57, .union 120 75),
  (9, .union 120 77), (9, .union 259 7), (73, .union 259 71), (9, .union 261 13), (21, .union 261 76),
  (51, .union 261 116), (33, .union 262 50), (49, .union 262 78), (82, .union 265 74), (30, .union 266 52),
  (3, .union 266 70), (37, .union 266 73), (82, .union 268 70), (82, .union 304 76), (19, .union 321 50),
  (51, .union 321 76), (61, .union 322 69), (61, .union 324 13), (28, .union 324 112), (14, .union 328 11),
  (23, .union 328 53), (40, .union 328 114), (167, .union 335 19), (167, .union 335 21), (167, .union 335 22),
  (100, .union 335 23), (167, .union 335 25), (167, .union 335 26), (100, .union 335 27), (167, .union 335 28),
  (100, .union 335 29), (100, .union 335 30), (167, .union 335 35), (167, .union 335 37), (167, .union 335 38),
  (100, .union 335 39), (167, .union 335 41), (167, .union 335 42), (100, .union 335 43), (167, .union 335 44),
  (100, .union 335 45), (100, .union 335 46), (174, .union 335 81), (174, .union 335 82), (109, .union 335 83),
  (174, .union 335 84), (109, .union 335 85), (109, .union 335 86), (174, .union 335 88), (109, .union 335 89),
  (109, .union 335 90), (109, .union 335 92), (174, .union 335 97), (174, .union 335 98), (109, .union 335 99),
  (174, .union 335 100), (109, .union 335 101), (109, .union 335 102), (174, .union 335 104), (109, .union 335 105),
  (109, .union 335 106), (109, .union 335 108), (82, .union 335 273), (82, .union 335 274), (82, .union 335 276),
  (82, .union 335 280), (82, .union 335 289), (82, .union 335 290), (82, .union 335 292), (82, .union 335 296),
  (89, .union 336 335), (89, .union 352 335), (160, .union 385 335), (160, .union 386 335), (91, .union 387 335),
  (160, .union 388 335), (91, .union 389 335), (91, .union 390 335), (160, .union 392 335), (91, .union 393 335),
  (91, .union 394 335), (91, .union 396 335), (146, .union 400 7), (2, .union 400 74), (11, .union 400 112),
  (91, .union 401 51), (9, .union 402 51), (82, .union 402 54), (2, .union 404 69), (91, .union 408 57),
  (152, .union 416 11), (7, .union 416 321), (2, .union 417 71), (89, .union 417 404), (2, .union 418 54),
  (88, .union 418 67), (78, .union 420 60), (13, .union 420 74), (19, .union 424 76), (43, .union 424 120),
  (28, .union 424 322), (91, .union 432 113), (167, .union 448 335), (100, .union 449 335), (100, .union 450 335),
  (100, .union 452 335), (100, .union 456 335), (8, .union 464 114), (58, .union 464 116), (12, .union 464 266),
  (11, .union 464 321), (11, .union 464 328), (97, .union 480 13), (3, .union 480 75), (900, .known 511),
  (611, .known 510), (611, .known 509), (611, .known 507), (611, .known 503), (611, .known 495),
  (611, .known 479), (628, .known 447), (800, .known 383), (548, .fixed 319 true), (2632, .fixed 351 false),
  (2632, .fixed 367 false), (1384, .fixed 463 false), (8393, .fixed 335 true)]

def nineOuterRepairCase141_3 : NineOuterCase nineOuterRepairShape141 where
  d := 319
  a := (some 335)
  proof := .leaf nineOuterRepairLP141_3 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 319 (some 335)) nineOuterRepairLP141_3 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_4 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (10, .score 6), (23, .score 8), (11, .union 49 7), (11, .union 49 11),
  (11, .union 49 13), (46, .union 49 14), (120, .union 50 13), (11, .union 50 14), (44, .union 84 11),
  (16, .union 85 56), (14, .union 85 57), (109, .union 89 86), (68, .union 92 58), (32, .union 97 58),
  (36, .union 98 85), (5, .union 99 60), (45, .union 100 11), (31, .union 100 51), (86, .union 100 57),
  (109, .union 101 90), (18, .union 102 60), (3, .union 104 85), (75, .union 105 54), (34, .union 105 84),
  (4, .union 106 85), (18, .union 106 92), (4, .union 108 11), (1, .union 108 82), (104, .union 108 99),
  (53, .union 112 11), (109, .union 113 14), (86, .union 114 53), (23, .union 114 92), (9, .union 116 11),
  (100, .union 116 15), (15, .union 120 7), (69, .union 120 51), (25, .union 120 54), (26, .union 259 13),
  (9, .union 259 83), (46, .union 259 98), (65, .union 261 49), (17, .union 261 112), (82, .union 262 97),
  (35, .union 265 50), (46, .union 265 56), (82, .union 266 56), (9, .union 268 13), (73, .union 268 82),
  (82, .union 304 81), (52, .union 336 7), (23, .union 336 52), (14, .union 336 53), (89, .union 352 7),
  (22, .union 385 49), (62, .union 385 52), (76, .union 385 84), (82, .union 386 52), (22, .union 386 56),
  (11, .union 386 82), (44, .union 386 112), (91, .union 387 98), (11, .union 388 84), (148, .union 388 88),
  (56, .union 389 81), (35, .union 389 85), (91, .union 390 102), (36, .union 392 81), (4, .union 392 84),
  (11, .union 392 88), (60, .union 392 97), (48, .union 392 112), (91, .union 393 104), (4, .union 394 84),
  (87, .union 394 106), (77, .union 396 60), (14, .union 396 88), (167, .union 399 19), (167, .union 399 21),
  (167, .union 399 22), (100, .union 399 23), (167, .union 399 25), (167, .union 399 26), (100, .union 399 27),
  (167, .union 399 28), (100, .union 399 29), (100, .union 399 30), (167, .union 399 35), (167, .union 399 37),
  (167, .union 399 38), (100, .union 399 39), (167, .union 399 41), (167, .union 399 42), (100, .union 399 43),
  (167, .union 399 44), (100, .union 399 45), (100, .union 399 46), (174, .union 399 67), (174, .union 399 69),
  (174, .union 399 70), (109, .union 399 71), (174, .union 399 73), (174, .union 399 74), (109, .union 399 75),
  (174, .union 399 76), (109, .union 399 77), (109, .union 399 78), (82, .union 399 273), (82, .union 399 274),
  (82, .union 399 276), (82, .union 399 280), (82, .union 399 289), (82, .union 399 290), (82, .union 399 292),
  (82, .union 399 296), (89, .union 399 321), (89, .union 399 322), (89, .union 399 324), (89, .union 399 328),
  (160, .union 400 399), (91, .union 401 399), (91, .union 402 399), (91, .union 404 399), (91, .union 408 399),
  (160, .union 416 399), (91, .union 417 399), (91, .union 418 399), (91, .union 420 399), (91, .union 424 399),
  (80, .union 432 104), (11, .union 432 112), (167, .union 448 399), (100, .union 449 399), (100, .union 450 399),
  (100, .union 452 399), (100, .union 456 399), (100, .union 464 83), (89, .union 480 82), (11, .union 480 100),
  (900, .known 511), (611, .known 510), (611, .known 509), (611, .known 507), (611, .known 503),
  (611, .known 495), (611, .known 479), (628, .known 447), (800, .known 383), (75, .fixed 127 false),
  (548, .fixed 319 true), (1869, .fixed 415 false), (1869, .fixed 431 false), (2034, .fixed 463 false), (7082, .fixed 399 true)]

def nineOuterRepairCase141_4 : NineOuterCase nineOuterRepairShape141 where
  d := 319
  a := (some 399)
  proof := .leaf nineOuterRepairLP141_4 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 319 (some 399)) nineOuterRepairLP141_4 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP141_5 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (10, .score 6), (23, .score 8), (11, .union 29 26), (11, .union 41 7),
  (27, .union 41 30), (11, .union 49 42), (11, .union 49 44), (11, .union 50 44), (84, .union 50 45),
  (9, .union 51 46), (46, .union 52 43), (11, .union 52 51), (72, .union 67 44), (74, .union 67 52),
  (82, .union 69 42), (44, .union 69 56), (20, .union 70 29), (28, .union 70 53), (90, .union 70 56),
  (23, .union 71 56), (79, .union 71 57), (133, .union 88 7), (13, .union 88 43), (45, .union 89 54),
  (16, .union 90 45), (72, .union 90 53), (21, .union 90 57), (55, .union 105 30), (109, .union 113 92),
  (69, .union 114 29), (34, .union 114 41), (7, .union 114 71), (45, .union 116 51), (64, .union 116 58),
  (58, .union 120 27), (28, .union 120 67), (82, .union 259 25), (82, .union 261 41), (18, .union 262 30),
  (16, .union 262 42), (47, .union 262 69), (9, .union 280 25), (64, .union 280 44), (9, .union 280 56),
  (9, .union 296 44), (9, .union 296 60), (55, .union 296 105), (9, .union 296 108), (82, .union 304 104),
  (54, .union 321 25), (35, .union 321 42), (89, .union 322 49), (56, .union 324 49), (33, .union 324 50),
  (22, .union 385 25), (137, .union 385 26), (13, .union 386 41), (22, .union 386 42), (22, .union 386 50),
  (36, .union 386 52), (11, .union 386 70), (56, .union 386 104), (41, .union 387 43), (16, .union 387 50),
  (34, .union 387 51), (22, .union 388 7), (36, .union 388 104), (101, .union 388 112), (18, .union 389 26),
  (73, .union 389 112), (91, .union 390 46), (42, .union 408 27), (25, .union 408 70), (23, .union 408 120),
  (91, .union 424 60), (55, .union 432 54), (36, .union 432 58), (167, .union 448 28), (27, .union 449 88),
  (64, .union 449 89), (9, .union 449 106), (100, .union 450 106), (100, .union 452 108), (167, .union 455 11),
  (167, .union 455 13), (167, .union 455 14), (100, .union 455 15), (167, .union 455 19), (167, .union 455 21),
  (167, .union 455 22), (100, .union 455 23), (167, .union 455 35), (167, .union 455 37), (167, .union 455 38),
  (100, .union 455 39), (174, .union 455 73), (174, .union 455 74), (109, .union 455 75), (174, .union 455 76),
  (109, .union 455 77), (109, .union 455 78), (174, .union 455 81), (174, .union 455 82), (109, .union 455 83),
  (174, .union 455 84), (109, .union 455 85), (109, .union 455 86), (174, .union 455 97), (174, .union 455 98),
  (109, .union 455 99), (174, .union 455 100), (109, .union 455 101), (109, .union 455 102), (82, .union 455 265),
  (82, .union 455 266), (82, .union 455 268), (82, .union 455 273), (82, .union 455 274), (82, .union 455 276),
  (82, .union 455 289), (82, .union 455 290), (82, .union 455 292), (89, .union 455 328), (89, .union 455 336),
  (89, .union 455 352), (160, .union 455 392), (91, .union 455 393), (91, .union 455 394), (91, .union 455 396),
  (160, .union 455 400), (91, .union 455 401), (91, .union 455 402), (91, .union 455 404), (160, .union 455 416),
  (91, .union 455 417), (91, .union 455 418), (91, .union 455 420), (100, .union 456 455), (100, .union 464 455),
  (100, .union 480 455), (900, .known 511), (611, .known 510), (611, .known 509), (611, .known 507),
  (611, .known 503), (611, .known 495), (611, .known 479), (628, .known 447), (800, .known 383),
  (8, .fixed 127 false), (548, .fixed 319 true), (1948, .fixed 463 false), (1948, .fixed 471 false), (1948, .fixed 487 false),
  (7112, .fixed 455 true)]

def nineOuterRepairCase141_5 : NineOuterCase nineOuterRepairShape141 where
  d := 319
  a := (some 455)
  proof := .leaf nineOuterRepairLP141_5 (lpPass_from_nineFast nineOuterRepairShape141 (shapeKnown 9 nineOuterRepairShape141)
    (outerFixed nineOuterRepairShape141 319 (some 455)) nineOuterRepairLP141_5 nineOuterRepairMask141 nineOuterRepairMask141OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
