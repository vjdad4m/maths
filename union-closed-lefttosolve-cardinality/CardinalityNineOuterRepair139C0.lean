import CardinalityNineOuterRepair139Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP139_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (23, .score 6), (23, .score 8), (75, .union 67 14), (65, .union 70 19), (21, .union 70 21),
  (28, .union 73 21), (33, .union 73 28), (54, .union 74 25), (29, .union 81 26), (42, .union 82 28),
  (11, .union 88 31), (9, .union 88 69), (11, .union 97 19), (11, .union 97 21), (86, .union 97 22),
  (11, .union 97 25), (18, .union 99 15), (47, .union 99 23), (5, .union 100 7), (11, .union 100 13),
  (11, .union 100 14), (25, .union 100 26), (11, .union 100 88), (6, .union 100 99), (96, .union 101 15),
  (19, .union 102 30), (11, .union 104 67), (14, .union 105 27), (96, .union 106 28), (96, .union 108 29),
  (147, .union 112 11), (3, .union 112 13), (11, .union 112 74), (72, .union 259 13), (17, .union 259 27),
  (52, .union 261 14), (37, .union 261 19), (56, .union 262 19), (33, .union 262 25), (4, .union 263 104),
  (55, .union 265 88), (33, .union 265 104), (41, .union 266 97), (47, .union 266 98), (4, .union 267 100),
  (61, .union 268 98), (28, .union 268 104), (1, .union 269 27), (2, .union 269 100), (4, .union 270 29),
  (89, .union 273 13), (37, .union 274 14), (52, .union 274 98), (4, .union 275 28), (32, .union 276 7),
  (57, .union 276 26), (25, .union 280 73), (60, .union 280 76), (4, .union 280 277), (4, .union 282 278),
  (75, .union 352 7), (7, .union 385 19), (7, .union 385 21), (89, .union 385 22), (3, .union 385 25),
  (59, .union 385 104), (74, .union 386 25), (7, .union 386 26), (26, .union 386 76), (57, .union 386 81),
  (7, .union 387 7), (68, .union 387 23), (26, .union 387 99), (57, .union 388 26), (77, .union 388 69),
  (29, .union 388 84), (78, .union 390 102), (22, .union 390 104), (56, .union 392 7), (108, .union 392 21),
  (82, .union 393 27), (14, .union 393 29), (100, .union 394 389), (96, .union 396 30), (4, .union 396 104),
  (21, .union 400 74), (57, .union 400 84), (86, .union 400 100), (96, .union 401 113), (96, .union 402 114),
  (4, .union 402 284), (96, .union 404 116), (4, .union 404 393), (96, .union 408 120), (4, .union 408 281),
  (28, .union 448 11), (44, .union 448 82), (4, .union 448 401), (82, .union 480 105), (900, .known 511),
  (618, .known 510), (618, .known 509), (618, .known 507), (618, .known 503), (618, .known 495),
  (800, .known 479), (800, .known 383), (355, .fixed 127 true)]

def nineOuterRepairCase139_0 : NineOuterCase nineOuterRepairShape139 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP139_0 (lpPass_from_nineFast nineOuterRepairShape139 (shapeKnown 9 nineOuterRepairShape139)
    (outerFixed nineOuterRepairShape139 127 none) nineOuterRepairLP139_0 nineOuterRepairMask139 nineOuterRepairMask139OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP139_1 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (27, .score 6), (27, .score 8), (41, .union 67 22), (14, .union 69 14), (73, .union 70 13),
  (82, .union 73 28), (77, .union 74 22), (5, .union 74 71), (9, .union 75 7), (82, .union 76 19),
  (9, .union 78 27), (82, .union 81 11), (64, .union 82 15), (18, .union 82 21), (23, .union 84 26),
  (41, .union 84 67), (9, .union 85 11), (18, .union 88 19), (9, .union 88 21), (36, .union 88 23),
  (9, .union 89 29), (9, .union 92 7), (91, .union 97 22), (45, .union 99 15), (45, .union 99 30),
  (18, .union 100 25), (127, .union 100 26), (41, .union 101 26), (50, .union 101 29), (82, .union 102 13),
  (9, .union 102 25), (32, .union 104 19), (18, .union 106 27), (18, .union 112 15), (50, .union 113 14),
  (5, .union 114 21), (32, .union 116 7), (59, .union 116 29), (50, .union 120 7), (41, .union 120 11),
  (82, .union 259 21), (14, .union 261 23), (68, .union 261 104), (41, .union 262 25), (18, .union 262 26),
  (23, .union 262 97), (9, .union 263 29), (18, .union 265 14), (64, .union 265 19), (82, .union 266 7),
  (9, .union 267 29), (82, .union 268 31), (9, .union 270 29), (36, .union 273 11), (45, .union 273 28),
  (82, .union 274 28), (9, .union 275 86), (23, .union 276 11), (36, .union 276 13), (5, .union 276 19),
  (18, .union 276 25), (9, .union 277 11), (9, .union 278 15), (36, .union 280 15), (45, .union 280 69),
  (9, .union 281 7), (9, .union 284 19), (18, .union 352 7), (127, .union 385 14), (18, .union 385 114),
  (45, .union 386 25), (36, .union 386 30), (23, .union 386 69), (41, .union 386 113), (73, .union 387 21),
  (18, .union 387 84), (77, .union 388 25), (9, .union 388 70), (32, .union 388 97), (27, .union 388 98),
  (55, .union 389 23), (9, .union 389 77), (18, .union 389 88), (9, .union 389 282), (91, .union 390 30),
  (118, .union 392 98), (27, .union 392 112), (91, .union 393 105), (18, .union 394 31), (73, .union 394 106),
  (91, .union 396 108), (45, .union 400 104), (100, .union 400 112), (82, .union 401 27), (9, .union 401 83),
  (5, .union 402 71), (9, .union 402 90), (68, .union 402 114), (9, .union 402 269), (64, .union 404 27),
  (27, .union 404 29), (23, .union 408 21), (68, .union 408 23), (18, .union 448 13), (9, .union 480 11),
  (900, .known 511), (645, .known 510), (645, .known 509), (645, .known 507), (645, .known 503),
  (645, .known 495), (800, .known 479), (800, .known 383), (700, .fixed 351 true)]

def nineOuterRepairCase139_1 : NineOuterCase nineOuterRepairShape139 where
  d := 351
  a := none
  proof := .leaf nineOuterRepairLP139_1 (lpPass_from_nineFast nineOuterRepairShape139 (shapeKnown 9 nineOuterRepairShape139)
    (outerFixed nineOuterRepairShape139 351 none) nineOuterRepairLP139_1 nineOuterRepairMask139 nineOuterRepairMask139OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP139_2 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (27, .score 6), (27, .score 8), (9, .union 67 13), (73, .union 67 29), (82, .union 69 14),
  (54, .union 70 21), (60, .union 73 28), (34, .union 74 21), (36, .union 74 22), (9, .union 75 28),
  (9, .union 78 13), (82, .union 81 11), (64, .union 82 28), (9, .union 83 29), (35, .union 84 11),
  (46, .union 84 23), (9, .union 85 74), (9, .union 86 13), (24, .union 88 15), (40, .union 88 21),
  (18, .union 88 27), (9, .union 89 31), (9, .union 90 23), (127, .union 97 22), (18, .union 97 26),
  (54, .union 98 28), (14, .union 100 31), (82, .union 101 15), (45, .union 102 11), (45, .union 102 25),
  (36, .union 104 22), (45, .union 104 23), (91, .union 105 27), (58, .union 112 13), (37, .union 112 14),
  (18, .union 112 27), (69, .union 113 108), (36, .union 114 29), (64, .union 120 7), (82, .union 259 13),
  (82, .union 261 19), (73, .union 262 25), (9, .union 262 77), (9, .union 263 116), (18, .union 265 14),
  (64, .union 265 19), (35, .union 266 29), (5, .union 266 100), (42, .union 266 104), (82, .union 268 21),
  (9, .union 269 27), (9, .union 270 28), (18, .union 273 7), (64, .union 273 30), (27, .union 274 11),
  (55, .union 274 114), (9, .union 275 15), (74, .union 276 26), (8, .union 276 76), (9, .union 277 31),
  (9, .union 278 27), (8, .union 280 14), (9, .union 280 19), (42, .union 280 98), (23, .union 280 104),
  (9, .union 281 101), (9, .union 282 22), (9, .union 284 27), (14, .union 352 28), (5, .union 352 112),
  (117, .union 385 26), (28, .union 385 70), (22, .union 386 73), (74, .union 386 76), (50, .union 386 98),
  (91, .union 387 99), (55, .union 388 19), (91, .union 388 25), (91, .union 389 30), (73, .union 390 23),
  (9, .union 390 30), (9, .union 390 71), (127, .union 392 7), (18, .union 392 82), (68, .union 393 31),
  (22, .union 393 108), (91, .union 394 106), (9, .union 396 30), (9, .union 396 92), (27, .union 396 112),
  (16, .union 400 13), (3, .union 400 74), (126, .union 400 100), (58, .union 401 15), (20, .union 401 29),
  (13, .union 401 113), (25, .union 402 13), (10, .union 402 116), (9, .union 402 267), (1, .union 402 393),
  (45, .union 402 396), (19, .union 404 11), (72, .union 404 116), (64, .union 408 14), (27, .union 408 120),
  (18, .union 448 27), (9, .union 480 113), (900, .known 511), (645, .known 510), (645, .known 509),
  (645, .known 507), (645, .known 503), (645, .known 495), (800, .known 479), (800, .known 383),
  (564, .fixed 367 true)]

def nineOuterRepairCase139_2 : NineOuterCase nineOuterRepairShape139 where
  d := 367
  a := none
  proof := .leaf nineOuterRepairLP139_2 (lpPass_from_nineFast nineOuterRepairShape139 (shapeKnown 9 nineOuterRepairShape139)
    (outerFixed nineOuterRepairShape139 367 none) nineOuterRepairLP139_2 nineOuterRepairMask139 nineOuterRepairMask139OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP139_3 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (27, .score 6), (27, .score 8), (64, .union 67 13), (18, .union 67 27), (9, .union 69 15),
  (9, .union 70 19), (73, .union 70 25), (9, .union 71 15), (18, .union 73 31), (9, .union 75 30),
  (18, .union 76 7), (27, .union 76 30), (9, .union 77 23), (9, .union 78 27), (82, .union 81 7),
  (9, .union 82 13), (73, .union 82 14), (9, .union 83 15), (82, .union 84 13), (9, .union 85 22),
  (38, .union 88 7), (18, .union 88 21), (9, .union 89 26), (9, .union 90 19), (9, .union 92 27),
  (73, .union 97 26), (18, .union 97 30), (47, .union 98 21), (54, .union 98 28), (80, .union 99 23),
  (24, .union 100 11), (45, .union 100 25), (65, .union 100 26), (91, .union 102 25), (13, .union 104 7),
  (47, .union 105 22), (91, .union 106 15), (37, .union 108 23), (45, .union 108 31), (74, .union 113 28),
  (8, .union 113 108), (13, .union 116 11), (9, .union 116 14), (55, .union 120 27), (36, .union 120 31),
  (55, .union 259 13), (27, .union 259 30), (43, .union 261 22), (18, .union 261 26), (11, .union 261 99),
  (73, .union 262 69), (9, .union 263 97), (18, .union 265 26), (64, .union 265 28), (45, .union 266 7),
  (36, .union 266 30), (9, .union 267 30), (82, .union 268 19), (9, .union 269 19), (9, .union 270 30),
  (82, .union 273 104), (57, .union 274 21), (25, .union 274 88), (9, .union 275 113), (82, .union 276 11),
  (9, .union 277 29), (9, .union 278 11), (82, .union 280 11), (9, .union 281 261), (9, .union 282 262),
  (9, .union 284 19), (18, .union 352 19), (127, .union 385 14), (17, .union 385 26), (1, .union 385 30),
  (68, .union 386 21), (77, .union 386 29), (1, .union 387 27), (44, .union 387 98), (45, .union 387 112),
  (64, .union 388 73), (82, .union 388 74), (91, .union 389 101), (46, .union 390 23), (44, .union 390 27),
  (109, .union 392 22), (36, .union 392 76), (19, .union 393 21), (17, .union 393 30), (12, .union 393 100),
  (43, .union 393 105), (73, .union 394 19), (18, .union 394 30), (69, .union 396 29), (45, .union 400 97),
  (100, .union 400 112), (18, .union 401 29), (51, .union 401 104), (22, .union 401 396), (91, .union 402 114),
  (13, .union 404 7), (9, .union 404 86), (69, .union 404 116), (55, .union 408 15), (36, .union 408 27),
  (18, .union 448 28), (9, .union 480 26), (900, .known 511), (645, .known 510), (645, .known 509),
  (645, .known 507), (645, .known 503), (645, .known 495), (800, .known 479), (800, .known 383),
  (427, .fixed 487 true)]

def nineOuterRepairCase139_3 : NineOuterCase nineOuterRepairShape139 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP139_3 (lpPass_from_nineFast nineOuterRepairShape139 (shapeKnown 9 nineOuterRepairShape139)
    (outerFixed nineOuterRepairShape139 487 none) nineOuterRepairLP139_3 nineOuterRepairMask139 nineOuterRepairMask139OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
