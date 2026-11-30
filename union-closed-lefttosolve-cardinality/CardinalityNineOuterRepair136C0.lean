import CardinalityNineOuterRepair136Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP136_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (27, .score 5),
  (19, .score 7), (17, .score 8), (26, .union 35 13), (54, .union 37 15), (2, .union 38 13),
  (9, .union 39 15), (9, .union 43 15), (124, .union 49 14), (3, .union 53 15), (7, .union 131 49),
  (82, .union 133 44), (14, .union 133 49), (42, .union 133 50), (104, .union 134 50), (8, .union 134 52),
  (45, .union 135 53), (138, .union 137 52), (99, .union 138 56), (12, .union 139 15), (16, .union 139 41),
  (64, .union 141 60), (64, .union 142 54), (9, .union 142 60), (11, .union 162 15), (11, .union 164 14),
  (11, .union 168 13), (17, .union 176 13), (24, .union 176 131), (9, .union 259 46), (39, .union 259 138),
  (94, .union 259 140), (11, .union 259 161), (56, .union 261 35), (45, .union 261 131), (45, .union 261 140),
  (28, .union 262 37), (82, .union 262 42), (43, .union 262 53), (28, .union 263 41), (9, .union 263 45),
  (8, .union 263 139), (17, .union 263 141), (61, .union 265 131), (27, .union 265 134), (9, .union 265 142),
  (80, .union 266 38), (46, .union 266 56), (91, .union 267 51), (9, .union 267 58), (91, .union 269 57),
  (9, .union 269 60), (27, .union 270 54), (73, .union 270 58), (11, .union 271 139), (26, .union 289 7),
  (26, .union 290 11), (26, .union 292 268), (26, .union 296 13), (89, .union 304 11), (19, .union 305 263),
  (19, .union 306 15), (19, .union 308 263), (19, .union 312 15), (48, .union 385 7), (34, .union 385 176),
  (7, .union 386 261), (74, .union 386 268), (9, .union 387 15), (56, .union 388 265), (26, .union 388 266),
  (9, .union 389 15), (9, .union 390 15), (45, .union 392 7), (37, .union 392 41), (9, .union 393 15),
  (9, .union 394 58), (9, .union 396 60), (35, .union 448 11), (110, .union 448 13), (17, .union 449 13),
  (74, .union 449 14), (2, .union 450 11), (37, .union 450 135), (53, .union 450 268), (91, .union 452 7),
  (57, .union 456 11), (34, .union 456 139), (900, .known 511), (645, .known 510), (645, .known 509),
  (645, .known 507), (645, .known 503), (800, .known 495), (800, .known 447), (443, .fixed 191 true)]

def nineOuterRepairCase136_0 : NineOuterCase nineOuterRepairShape136 where
  d := 191
  a := none
  proof := .leaf nineOuterRepairLP136_0 (lpPass_from_nineFast nineOuterRepairShape136 (shapeKnown 9 nineOuterRepairShape136)
    (outerFixed nineOuterRepairShape136 191 none) nineOuterRepairLP136_0 nineOuterRepairMask136 nineOuterRepairMask136OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP136_1 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (27, .score 5),
  (18, .score 7), (18, .score 8), (82, .union 35 13), (9, .union 41 14), (9, .union 43 14),
  (10, .union 51 15), (91, .union 54 15), (26, .union 60 15), (27, .union 131 42), (15, .union 131 49),
  (84, .union 131 50), (4, .union 133 42), (68, .union 134 49), (58, .union 134 52), (72, .union 137 41),
  (74, .union 137 52), (74, .union 138 56), (80, .union 139 51), (82, .union 140 37), (1, .union 140 50),
  (40, .union 141 60), (91, .union 142 58), (19, .union 161 14), (19, .union 162 11), (19, .union 164 11),
  (19, .union 168 14), (83, .union 176 14), (10, .union 177 139), (5, .union 184 14), (5, .union 184 141),
  (82, .union 259 38), (63, .union 259 140), (6, .union 261 52), (72, .union 261 56), (26, .union 261 60),
  (42, .union 261 141), (60, .union 262 50), (71, .union 262 138), (4, .union 262 141), (9, .union 263 39),
  (9, .union 263 46), (1, .union 265 41), (82, .union 265 44), (9, .union 265 45), (19, .union 266 131),
  (126, .union 266 133), (42, .union 267 57), (51, .union 268 42), (9, .union 268 53), (49, .union 268 57),
  (16, .union 268 133), (10, .union 268 178), (10, .union 268 180), (8, .union 269 52), (82, .union 269 53),
  (18, .union 289 267), (18, .union 290 7), (18, .union 292 7), (18, .union 296 267), (11, .union 304 11),
  (71, .union 304 263), (9, .union 305 262), (9, .union 306 265), (9, .union 308 14), (62, .union 385 49),
  (19, .union 385 134), (82, .union 386 7), (9, .union 387 15), (29, .union 388 14), (10, .union 388 15),
  (43, .union 388 265), (9, .union 389 15), (9, .union 390 13), (82, .union 392 11), (9, .union 393 15),
  (9, .union 394 15), (9, .union 396 312), (118, .union 448 13), (27, .union 448 14), (91, .union 449 135),
  (1, .union 450 139), (90, .union 450 270), (12, .union 452 7), (78, .union 452 11), (79, .union 456 7),
  (12, .union 456 267), (900, .known 511), (645, .known 510), (645, .known 509), (645, .known 507),
  (645, .known 503), (800, .known 495), (800, .known 447), (700, .fixed 431 true)]

def nineOuterRepairCase136_1 : NineOuterCase nineOuterRepairShape136 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP136_1 (lpPass_from_nineFast nineOuterRepairShape136 (shapeKnown 9 nineOuterRepairShape136)
    (outerFixed nineOuterRepairShape136 431 none) nineOuterRepairLP136_1 nineOuterRepairMask136 nineOuterRepairMask136OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP136_2 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (8, .score 3), (27, .score 5),
  (18, .score 7), (19, .score 8), (82, .union 35 13), (6, .union 45 15), (91, .union 53 15),
  (22, .union 58 15), (82, .union 131 41), (32, .union 131 42), (101, .union 133 49), (34, .union 133 50),
  (10, .union 133 61), (101, .union 134 50), (9, .union 135 39), (68, .union 135 54), (3, .union 137 49),
  (123, .union 137 52), (16, .union 138 52), (90, .union 138 56), (11, .union 138 59), (29, .union 140 38),
  (31, .union 140 44), (62, .union 140 56), (100, .union 141 60), (2, .union 143 51), (8, .union 143 57),
  (9, .union 161 11), (8, .union 161 131), (17, .union 162 7), (17, .union 164 14), (24, .union 168 11),
  (8, .union 177 15), (17, .union 184 142), (82, .union 259 37), (57, .union 259 42), (58, .union 261 44),
  (81, .union 261 176), (41, .union 262 49), (6, .union 262 52), (23, .union 262 131), (13, .union 262 135),
  (17, .union 263 139), (66, .union 263 142), (25, .union 265 38), (18, .union 265 43), (44, .union 265 134),
  (35, .union 265 138), (1, .union 265 143), (8, .union 265 178), (8, .union 265 180), (27, .union 266 38),
  (78, .union 266 58), (11, .union 266 62), (30, .union 266 140), (3, .union 267 46), (89, .union 267 51),
  (15, .union 268 46), (22, .union 268 54), (25, .union 268 137), (83, .union 268 139), (92, .union 269 57),
  (12, .union 270 45), (2, .union 271 61), (11, .union 289 7), (11, .union 290 11), (11, .union 292 7),
  (18, .union 296 14), (19, .union 304 15), (56, .union 304 262), (9, .union 312 15), (75, .union 385 7),
  (65, .union 386 11), (10, .union 386 50), (75, .union 388 13), (5, .union 392 7), (70, .union 392 14),
  (7, .union 392 41), (9, .union 393 15), (9, .union 394 15), (9, .union 396 15), (108, .union 448 11),
  (30, .union 448 14), (82, .union 449 14), (17, .union 450 142), (65, .union 450 270), (60, .union 452 13),
  (6, .union 452 265), (15, .union 452 270), (91, .union 456 7), (900, .known 511), (646, .known 510),
  (646, .known 509), (646, .known 507), (663, .known 503), (800, .known 495), (800, .known 447),
  (579, .fixed 439 true)]

def nineOuterRepairCase136_2 : NineOuterCase nineOuterRepairShape136 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP136_2 (lpPass_from_nineFast nineOuterRepairShape136 (shapeKnown 9 nineOuterRepairShape136)
    (outerFixed nineOuterRepairShape136 439 none) nineOuterRepairLP136_2 nineOuterRepairMask136 nineOuterRepairMask136OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP136_3 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (27, .score 5),
  (18, .score 7), (18, .score 8), (9, .union 39 14), (82, .union 41 15), (9, .union 42 13),
  (64, .union 49 14), (64, .union 58 15), (1, .union 131 13), (1, .union 131 51), (64, .union 133 50),
  (79, .union 133 52), (26, .union 134 44), (63, .union 134 56), (90, .union 135 54), (39, .union 138 37),
  (72, .union 139 57), (82, .union 140 38), (16, .union 141 42), (57, .union 142 42), (18, .union 161 134),
  (18, .union 162 13), (18, .union 164 138), (18, .union 168 14), (44, .union 176 11), (38, .union 176 134),
  (9, .union 177 139), (9, .union 178 139), (9, .union 180 13), (9, .union 184 15), (72, .union 259 35),
  (73, .union 259 138), (24, .union 261 37), (17, .union 261 53), (23, .union 261 131), (126, .union 262 137),
  (15, .union 262 138), (90, .union 263 51), (1, .union 263 54), (2, .union 265 37), (56, .union 265 44),
  (67, .union 265 52), (83, .union 266 56), (63, .union 266 140), (19, .union 267 57), (27, .union 267 58),
  (23, .union 267 131), (10, .union 268 35), (39, .union 268 131), (74, .union 268 141), (23, .union 268 142),
  (17, .union 269 37), (74, .union 269 53), (91, .union 270 60), (5, .union 289 7), (14, .union 289 11),
  (19, .union 290 11), (19, .union 292 137), (19, .union 296 265), (82, .union 304 261), (10, .union 305 267),
  (10, .union 306 13), (10, .union 308 15), (10, .union 312 267), (82, .union 385 49), (82, .union 386 50),
  (4, .union 387 11), (5, .union 387 262), (73, .union 388 7), (9, .union 388 46), (9, .union 389 43),
  (8, .union 390 13), (1, .union 390 267), (65, .union 392 7), (16, .union 392 13), (9, .union 393 13),
  (9, .union 394 45), (7, .union 396 15), (2, .union 396 265), (66, .union 448 7), (50, .union 448 13),
  (29, .union 448 14), (37, .union 449 11), (54, .union 449 13), (89, .union 450 14), (2, .union 450 133),
  (24, .union 452 13), (57, .union 452 131), (10, .union 452 142), (91, .union 456 11), (900, .known 511),
  (645, .known 510), (645, .known 509), (645, .known 507), (645, .known 503), (800, .known 495),
  (800, .known 447), (292, .fixed 463 true)]

def nineOuterRepairCase136_3 : NineOuterCase nineOuterRepairShape136 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP136_3 (lpPass_from_nineFast nineOuterRepairShape136 (shapeKnown 9 nineOuterRepairShape136)
    (outerFixed nineOuterRepairShape136 463 none) nineOuterRepairLP136_3 nineOuterRepairMask136 nineOuterRepairMask136OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP136_4 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (8, .score 3), (27, .score 5),
  (19, .score 7), (18, .score 8), (48, .union 41 14), (35, .union 42 13), (5, .union 45 15),
  (96, .union 57 15), (6, .union 58 15), (11, .union 59 13), (37, .union 131 44), (111, .union 133 49),
  (17, .union 133 50), (28, .union 134 49), (111, .union 134 50), (11, .union 135 46), (26, .union 137 41),
  (17, .union 137 50), (72, .union 137 52), (11, .union 137 61), (18, .union 138 52), (55, .union 140 52),
  (44, .union 140 56), (39, .union 141 60), (92, .union 142 58), (2, .union 143 57), (11, .union 161 13),
  (11, .union 162 7), (11, .union 164 11), (49, .union 176 11), (74, .union 259 35), (63, .union 259 37),
  (9, .union 259 184), (128, .union 261 138), (8, .union 262 35), (6, .union 262 41), (102, .union 262 131),
  (8, .union 262 135), (20, .union 262 137), (91, .union 263 53), (82, .union 265 38), (52, .union 265 44),
  (18, .union 265 168), (13, .union 266 45), (6, .union 266 49), (90, .union 266 56), (43, .union 266 60),
  (91, .union 267 51), (19, .union 268 37), (54, .union 268 42), (18, .union 268 56), (53, .union 268 141),
  (9, .union 269 39), (18, .union 269 43), (8, .union 269 46), (18, .union 269 60), (46, .union 269 140),
  (9, .union 270 41), (91, .union 270 54), (11, .union 271 62), (17, .union 289 15), (17, .union 290 7),
  (17, .union 292 11), (24, .union 296 13), (81, .union 304 7), (8, .union 305 268), (8, .union 306 14),
  (8, .union 308 13), (17, .union 312 261), (49, .union 385 15), (25, .union 385 176), (49, .union 386 11),
  (25, .union 386 14), (75, .union 388 14), (38, .union 392 7), (43, .union 392 11), (2, .union 393 57),
  (2, .union 394 58), (7, .union 394 393), (9, .union 396 15), (127, .union 448 13), (11, .union 448 133),
  (7, .union 449 14), (64, .union 449 135), (11, .union 449 139), (82, .union 450 139), (61, .union 452 7),
  (21, .union 452 11), (2, .union 456 7), (26, .union 456 11), (54, .union 456 14), (9, .union 456 267),
  (900, .known 511), (646, .known 510), (646, .known 509), (646, .known 507), (663, .known 503),
  (800, .known 495), (800, .known 447), (579, .fixed 487 true)]

def nineOuterRepairCase136_4 : NineOuterCase nineOuterRepairShape136 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP136_4 (lpPass_from_nineFast nineOuterRepairShape136 (shapeKnown 9 nineOuterRepairShape136)
    (outerFixed nineOuterRepairShape136 487 none) nineOuterRepairLP136_4 nineOuterRepairMask136 nineOuterRepairMask136OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP136_5 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (8, .score 2), (8, .score 3), (27, .score 5),
  (19, .score 7), (19, .score 8), (85, .union 37 11), (4, .union 42 13), (115, .union 49 14),
  (24, .union 133 44), (100, .union 133 52), (100, .union 134 50), (22, .union 134 56), (87, .union 135 54),
  (85, .union 137 38), (61, .union 137 44), (52, .union 138 52), (87, .union 139 57), (16, .union 140 61),
  (89, .union 141 60), (81, .union 142 58), (19, .union 142 60), (11, .union 161 11), (11, .union 162 14),
  (21, .union 164 7), (21, .union 168 13), (78, .union 176 13), (13, .union 180 14), (13, .union 184 7),
  (57, .union 259 42), (79, .union 259 140), (2, .union 261 50), (102, .union 261 56), (42, .union 261 131),
  (28, .union 262 56), (94, .union 262 138), (11, .union 263 44), (76, .union 263 51), (39, .union 265 50),
  (83, .union 265 131), (24, .union 265 134), (85, .union 266 41), (6, .union 266 51), (14, .union 267 58),
  (6, .union 267 143), (75, .union 268 35), (22, .union 268 46), (19, .union 268 53), (8, .union 268 57),
  (16, .union 268 62), (16, .union 268 133), (24, .union 269 42), (76, .union 269 53), (9, .union 270 39),
  (22, .union 270 45), (27, .union 270 49), (3, .union 270 54), (6, .union 271 133), (11, .union 289 15),
  (21, .union 292 11), (21, .union 296 13), (28, .union 304 13), (39, .union 304 14), (10, .union 308 7),
  (3, .union 308 15), (13, .union 312 15), (2, .union 385 7), (9, .union 385 43), (61, .union 385 140),
  (62, .union 386 7), (10, .union 386 304), (82, .union 388 15), (5, .union 389 7), (5, .union 390 54),
  (43, .union 392 7), (27, .union 392 11), (11, .union 392 290), (5, .union 394 13), (18, .union 396 13),
  (53, .union 448 7), (44, .union 448 13), (42, .union 448 14), (23, .union 449 262), (55, .union 449 266),
  (11, .union 450 131), (67, .union 450 267), (47, .union 452 11), (38, .union 452 270), (5, .union 452 393),
  (17, .union 456 11), (74, .union 456 15), (11, .union 460 141), (900, .known 511), (638, .known 510),
  (638, .known 509), (662, .known 507), (662, .known 503), (800, .known 495), (800, .known 447),
  (457, .fixed 499 true)]

def nineOuterRepairCase136_5 : NineOuterCase nineOuterRepairShape136 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP136_5 (lpPass_from_nineFast nineOuterRepairShape136 (shapeKnown 9 nineOuterRepairShape136)
    (outerFixed nineOuterRepairShape136 499 none) nineOuterRepairLP136_5 nineOuterRepairMask136 nineOuterRepairMask136OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
