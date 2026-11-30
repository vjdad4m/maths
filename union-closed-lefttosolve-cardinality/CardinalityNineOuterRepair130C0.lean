import CardinalityNineOuterRepair130Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP130_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (26, .score 4), (16, .score 6),
  (19, .score 7), (10, .score 8), (51, .union 67 19), (74, .union 67 25), (17, .union 67 28),
  (74, .union 69 25), (81, .union 88 7), (75, .union 131 70), (22, .union 133 70), (15, .union 135 27),
  (3, .union 145 71), (58, .union 152 70), (26, .union 152 133), (9, .union 154 7), (9, .union 156 135),
  (5, .union 196 29), (15, .union 198 145), (4, .union 259 28), (37, .union 259 82), (89, .union 259 193),
  (19, .union 259 194), (45, .union 259 196), (37, .union 261 81), (34, .union 261 90), (34, .union 261 92),
  (22, .union 261 135), (18, .union 261 148), (39, .union 261 196), (33, .union 262 19), (11, .union 262 26),
  (4, .union 262 69), (16, .union 262 88), (12, .union 262 133), (9, .union 262 153), (32, .union 262 194),
  (15, .union 262 195), (94, .union 263 30), (4, .union 263 84), (38, .union 263 194), (15, .union 263 197),
  (3, .union 273 133), (77, .union 274 7), (5, .union 276 7), (73, .union 276 133), (91, .union 280 134),
  (11, .union 280 261), (47, .union 281 262), (57, .union 282 71), (2, .union 321 21), (84, .union 321 22),
  (61, .union 321 26), (78, .union 322 26), (33, .union 322 84), (7, .union 322 88), (79, .union 323 27),
  (12, .union 323 281), (61, .union 324 131), (45, .union 324 134), (42, .union 324 280), (3, .union 325 25),
  (85, .union 325 284), (34, .union 326 89), (30, .union 326 135), (30, .union 336 7), (7, .union 344 67),
  (2, .union 344 69), (15, .union 344 262), (18, .union 385 146), (74, .union 385 273), (26, .union 385 282),
  (129, .union 386 28), (9, .union 387 23), (23, .union 387 29), (34, .union 387 71), (69, .union 388 69),
  (27, .union 388 281), (3, .union 388 282), (30, .union 388 322), (66, .union 389 29), (3, .union 390 325),
  (11, .union 400 385), (82, .union 448 21), (6, .union 449 71), (6, .union 450 69), (6, .union 452 67),
  (28, .union 480 326), (63, .union 480 390), (900, .known 511), (640, .known 510), (640, .known 509),
  (640, .known 507), (800, .known 503), (800, .known 479), (543, .fixed 223 true)]

def nineOuterRepairCase130_0 : NineOuterCase nineOuterRepairShape130 where
  d := 223
  a := none
  proof := .leaf nineOuterRepairLP130_0 (lpPass_from_nineFast nineOuterRepairShape130 (shapeKnown 9 nineOuterRepairShape130)
    (outerFixed nineOuterRepairShape130 223 none) nineOuterRepairLP130_0 nineOuterRepairMask130 nineOuterRepairMask130OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP130_1 : ShapeLPCombo 9 := [
  (10, .score 0), (9, .score 1), (9, .score 2), (26, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (69, .union 67 28), (88, .union 69 22), (26, .union 69 28),
  (20, .union 71 25), (34, .union 71 27), (48, .union 82 7), (83, .union 88 7), (42, .union 131 19),
  (47, .union 133 27), (82, .union 134 21), (8, .union 134 29), (30, .union 134 90), (84, .union 135 30),
  (25, .union 154 135), (49, .union 193 146), (70, .union 193 152), (12, .union 195 27), (20, .union 198 92),
  (44, .union 198 131), (7, .union 208 7), (45, .union 259 69), (9, .union 259 154), (105, .union 259 196),
  (41, .union 261 81), (17, .union 261 90), (46, .union 261 134), (42, .union 261 145), (11, .union 261 154),
  (4, .union 262 25), (31, .union 262 29), (50, .union 262 194), (19, .union 262 196), (55, .union 262 197),
  (25, .union 263 92), (36, .union 263 195), (40, .union 273 7), (24, .union 274 7), (22, .union 274 70),
  (1, .union 276 7), (110, .union 280 70), (35, .union 281 131), (45, .union 282 263), (113, .union 321 133),
  (4, .union 321 262), (123, .union 322 26), (9, .union 323 23), (39, .union 323 89), (6, .union 323 284),
  (31, .union 324 26), (46, .union 324 84), (28, .union 324 88), (16, .union 324 284), (51, .union 325 29),
  (42, .union 326 19), (10, .union 326 131), (8, .union 326 284), (42, .union 385 152), (75, .union 385 194),
  (33, .union 386 70), (47, .union 386 148), (44, .union 386 276), (54, .union 387 71), (1, .union 387 281),
  (123, .union 388 25), (40, .union 389 153), (13, .union 389 284), (15, .union 390 30), (47, .union 390 156),
  (5, .union 400 131), (57, .union 448 28), (25, .union 448 131), (1, .union 449 131), (9, .union 450 195),
  (3, .union 452 154), (4, .union 452 336), (91, .union 480 67), (900, .known 511), (630, .known 510),
  (645, .known 509), (642, .known 507), (800, .known 503), (800, .known 479), (700, .fixed 471 true)]

def nineOuterRepairCase130_1 : NineOuterCase nineOuterRepairShape130 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP130_1 (lpPass_from_nineFast nineOuterRepairShape130 (shapeKnown 9 nineOuterRepairShape130)
    (outerFixed nineOuterRepairShape130 471 none) nineOuterRepairLP130_1 nineOuterRepairMask130 nineOuterRepairMask130OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP130_2 : ShapeLPCombo 9 := [
  (13, .score 0), (11, .score 1), (3, .score 2), (26, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (117, .union 67 28), (11, .union 70 28), (55, .union 71 30),
  (14, .union 81 7), (4, .union 89 69), (25, .union 90 71), (14, .union 131 21), (7, .union 133 27),
  (42, .union 133 70), (100, .union 133 92), (45, .union 134 19), (37, .union 134 21), (18, .union 134 23),
  (15, .union 134 27), (62, .union 135 29), (39, .union 135 30), (13, .union 135 84), (14, .union 145 7),
  (31, .union 146 7), (75, .union 152 7), (25, .union 154 70), (11, .union 156 134), (38, .union 193 148),
  (41, .union 194 84), (12, .union 196 82), (3, .union 196 84), (59, .union 196 88), (4, .union 197 153),
  (32, .union 197 156), (19, .union 198 82), (25, .union 259 21), (10, .union 259 28), (29, .union 259 133),
  (51, .union 259 193), (23, .union 261 22), (22, .union 261 27), (22, .union 261 156), (90, .union 261 196),
  (123, .union 262 25), (34, .union 262 71), (33, .union 262 152), (49, .union 263 88), (5, .union 273 259),
  (24, .union 276 69), (21, .union 276 261), (108, .union 280 70), (4, .union 281 262), (25, .union 282 134),
  (39, .union 284 263), (63, .union 321 26), (105, .union 322 131), (27, .union 324 21), (97, .union 324 22),
  (39, .union 324 276), (8, .union 325 70), (32, .union 325 84), (35, .union 325 198), (45, .union 326 30),
  (51, .union 326 148), (76, .union 385 26), (1, .union 385 152), (13, .union 385 263), (80, .union 386 69),
  (25, .union 386 321), (59, .union 388 28), (64, .union 388 194), (9, .union 388 273), (31, .union 388 274),
  (9, .union 389 156), (5, .union 389 276), (61, .union 389 284), (70, .union 390 69), (26, .union 390 156),
  (75, .union 448 7), (57, .union 452 29), (43, .union 480 134), (38, .union 480 197), (2, .union 484 67),
  (42, .union 484 198), (14, .union 484 263), (900, .known 511), (571, .known 510), (611, .known 509),
  (752, .known 507), (800, .known 503), (800, .known 479), (658, .fixed 475 true)]

def nineOuterRepairCase130_2 : NineOuterCase nineOuterRepairShape130 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP130_2 (lpPass_from_nineFast nineOuterRepairShape130 (shapeKnown 9 nineOuterRepairShape130)
    (outerFixed nineOuterRepairShape130 475 none) nineOuterRepairLP130_2 nineOuterRepairMask130 nineOuterRepairMask130OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP130_3 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (10, .score 2), (26, .score 4), (14, .score 6),
  (16, .score 7), (15, .score 8), (9, .union 69 23), (30, .union 69 26), (9, .union 70 19),
  (62, .union 71 21), (39, .union 84 69), (95, .union 88 7), (52, .union 89 71), (95, .union 131 28),
  (23, .union 135 25), (77, .union 135 27), (40, .union 145 70), (34, .union 148 69), (57, .union 152 131),
  (48, .union 152 134), (22, .union 154 7), (80, .union 193 19), (48, .union 194 7), (8, .union 194 82),
  (44, .union 195 90), (17, .union 195 154), (7, .union 198 26), (4, .union 208 69), (83, .union 259 22),
  (84, .union 259 196), (65, .union 261 29), (34, .union 261 82), (6, .union 261 197), (26, .union 262 29),
  (11, .union 262 82), (41, .union 262 146), (15, .union 262 153), (68, .union 262 194), (14, .union 263 26),
  (49, .union 263 30), (46, .union 263 197), (47, .union 273 69), (47, .union 274 261), (41, .union 276 134),
  (112, .union 280 70), (23, .union 282 134), (21, .union 282 196), (67, .union 321 25), (51, .union 321 28),
  (52, .union 322 81), (21, .union 322 88), (24, .union 322 134), (23, .union 323 27), (47, .union 323 281),
  (107, .union 324 133), (16, .union 324 134), (37, .union 325 7), (24, .union 325 92), (20, .union 326 92),
  (4, .union 326 282), (39, .union 326 284), (103, .union 385 26), (9, .union 385 67), (7, .union 385 84),
  (46, .union 386 133), (41, .union 386 193), (8, .union 386 261), (2, .union 386 274), (11, .union 386 321),
  (11, .union 386 336), (23, .union 387 153), (33, .union 387 322), (25, .union 388 30), (84, .union 388 67),
  (3, .union 388 70), (47, .union 389 198), (18, .union 390 30), (30, .union 390 156), (19, .union 448 21),
  (62, .union 448 25), (8, .union 449 131), (9, .union 450 90), (78, .union 480 67), (2, .union 480 193),
  (11, .union 480 196), (900, .known 511), (643, .known 510), (645, .known 509), (628, .known 507),
  (800, .known 503), (800, .known 479), (308, .fixed 487 true)]

def nineOuterRepairCase130_3 : NineOuterCase nineOuterRepairShape130 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP130_3 (lpPass_from_nineFast nineOuterRepairShape130 (shapeKnown 9 nineOuterRepairShape130)
    (outerFixed nineOuterRepairShape130 487 none) nineOuterRepairLP130_3 nineOuterRepairMask130 nineOuterRepairMask130OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP130_4 : ShapeLPCombo 9 := [
  (11, .score 0), (13, .score 1), (3, .score 2), (26, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (91, .union 69 26), (11, .union 69 28), (21, .union 70 22),
  (106, .union 71 30), (17, .union 81 70), (89, .union 84 7), (4, .union 90 67), (120, .union 131 25),
  (12, .union 133 30), (14, .union 133 82), (51, .union 133 92), (37, .union 134 28), (11, .union 134 29),
  (42, .union 134 69), (59, .union 135 29), (11, .union 148 69), (60, .union 152 7), (55, .union 156 135),
  (51, .union 193 88), (1, .union 194 21), (14, .union 194 146), (45, .union 196 19), (33, .union 196 28),
  (25, .union 197 153), (43, .union 198 27), (14, .union 259 133), (31, .union 259 145), (18, .union 261 23),
  (32, .union 261 26), (57, .union 261 88), (56, .union 261 194), (29, .union 262 28), (48, .union 262 152),
  (85, .union 262 196), (31, .union 263 198), (31, .union 273 70), (14, .union 274 133), (60, .union 276 7),
  (29, .union 276 69), (108, .union 280 70), (25, .union 281 134), (4, .union 282 261), (81, .union 284 263),
  (13, .union 321 81), (25, .union 321 89), (18, .union 321 194), (15, .union 321 262), (89, .union 322 133),
  (15, .union 324 21), (31, .union 324 22), (49, .union 324 92), (5, .union 324 134), (54, .union 324 193),
  (10, .union 324 284), (69, .union 325 29), (27, .union 325 67), (23, .union 326 197), (20, .union 385 25),
  (8, .union 385 71), (78, .union 385 148), (89, .union 386 67), (104, .union 388 21), (51, .union 388 22),
  (9, .union 388 284), (44, .union 389 28), (52, .union 389 326), (43, .union 390 28), (4, .union 390 154),
  (28, .union 390 261), (75, .union 448 259), (10, .union 452 69), (45, .union 452 156), (2, .union 452 263),
  (48, .union 480 197), (33, .union 480 321), (58, .union 484 134), (900, .known 511), (611, .known 510),
  (571, .known 509), (752, .known 507), (800, .known 503), (800, .known 479), (658, .fixed 499 true)]

def nineOuterRepairCase130_4 : NineOuterCase nineOuterRepairShape130 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP130_4 (lpPass_from_nineFast nineOuterRepairShape130 (shapeKnown 9 nineOuterRepairShape130)
    (outerFixed nineOuterRepairShape130 499 none) nineOuterRepairLP130_4 nineOuterRepairMask130 nineOuterRepairMask130OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP130_5 : ShapeLPCombo 9 := [
  (12, .score 0), (6, .score 1), (6, .score 2), (27, .score 4), (16, .score 6),
  (16, .score 7), (16, .score 8), (111, .union 67 22), (17, .union 67 26), (70, .union 69 28),
  (24, .union 70 23), (11, .union 70 26), (83, .union 70 27), (90, .union 71 29), (4, .union 84 7),
  (54, .union 131 21), (27, .union 131 70), (17, .union 133 27), (20, .union 133 28), (37, .union 133 90),
  (82, .union 134 88), (55, .union 146 133), (23, .union 148 131), (99, .union 152 7), (41, .union 154 70),
  (11, .union 154 134), (57, .union 156 135), (24, .union 193 26), (15, .union 194 22), (19, .union 196 23),
  (10, .union 196 29), (9, .union 196 89), (4, .union 196 154), (24, .union 198 30), (19, .union 198 90),
  (26, .union 259 19), (27, .union 259 69), (55, .union 259 82), (52, .union 259 194), (70, .union 261 28),
  (18, .union 261 145), (65, .union 261 193), (11, .union 262 21), (133, .union 262 25), (11, .union 262 28),
  (42, .union 262 196), (33, .union 263 30), (57, .union 263 92), (27, .union 263 134), (18, .union 263 196),
  (18, .union 273 7), (55, .union 274 7), (55, .union 276 7), (1, .union 280 69), (59, .union 280 194),
  (7, .union 282 261), (44, .union 284 71), (12, .union 284 196), (41, .union 321 134), (75, .union 322 26),
  (52, .union 322 84), (43, .union 323 135), (17, .union 324 88), (30, .union 324 133), (36, .union 324 134),
  (43, .union 324 197), (9, .union 325 26), (35, .union 325 135), (91, .union 326 30), (41, .union 385 19),
  (48, .union 385 321), (22, .union 386 19), (62, .union 386 69), (2, .union 386 70), (39, .union 386 280),
  (32, .union 387 67), (12, .union 387 196), (42, .union 388 31), (32, .union 388 148), (43, .union 388 195),
  (9, .union 388 281), (35, .union 389 26), (9, .union 389 153), (24, .union 390 21), (18, .union 390 81),
  (49, .union 390 282), (55, .union 448 131), (8, .union 480 70), (48, .union 480 198), (900, .known 511),
  (603, .known 510), (693, .known 509), (693, .known 507), (800, .known 503), (800, .known 479),
  (511, .fixed 505 true)]

def nineOuterRepairCase130_5 : NineOuterCase nineOuterRepairShape130 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP130_5 (lpPass_from_nineFast nineOuterRepairShape130 (shapeKnown 9 nineOuterRepairShape130)
    (outerFixed nineOuterRepairShape130 505 none) nineOuterRepairLP130_5 nineOuterRepairMask130 nineOuterRepairMask130OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
