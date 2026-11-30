import CardinalityNineOuterRepair111Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP111_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (18, .score 3), (18, .score 4), (17, .score 6),
  (17, .score 7), (11, .score 8), (41, .union 67 25), (21, .union 82 73), (32, .union 92 29),
  (90, .union 131 28), (59, .union 137 67), (30, .union 137 81), (32, .union 138 26), (62, .union 146 28),
  (9, .union 147 81), (27, .union 152 146), (32, .union 156 25), (46, .union 193 19), (50, .union 193 81),
  (32, .union 194 19), (9, .union 195 75), (9, .union 200 152), (16, .union 208 19), (9, .union 259 139),
  (72, .union 259 145), (34, .union 259 200), (9, .union 265 25), (18, .union 265 74), (39, .union 266 19),
  (59, .union 267 29), (70, .union 273 74), (78, .union 274 11), (23, .union 284 194), (59, .union 284 275),
  (52, .union 321 131), (57, .union 321 138), (16, .union 321 145), (91, .union 322 30), (68, .union 323 82),
  (57, .union 328 273), (57, .union 336 11), (25, .union 336 259), (49, .union 385 26), (27, .union 385 208),
  (50, .union 385 274), (8, .union 385 322), (42, .union 386 67), (68, .union 386 73), (24, .union 386 328),
  (68, .union 387 280), (41, .union 392 194), (40, .union 392 259), (36, .union 400 88), (10, .union 400 321),
  (36, .union 400 322), (89, .union 448 266), (9, .union 449 195), (3, .union 450 19), (7, .union 450 280),
  (100, .union 480 265), (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507),
  (800, .known 479), (533, .fixed 223 true)]

def nineOuterRepairCase111_0 : NineOuterCase nineOuterRepairShape111 where
  d := 223
  a := none
  proof := .leaf nineOuterRepairLP111_0 (lpPass_from_nineFast nineOuterRepairShape111 (shapeKnown 9 nineOuterRepairShape111)
    (outerFixed nineOuterRepairShape111 223 none) nineOuterRepairLP111_0 nineOuterRepairMask111 nineOuterRepairMask111OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP111_1 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (16, .score 3), (16, .score 4), (14, .score 6),
  (14, .score 7), (14, .score 8), (900, .known 511), (587, .known 510), (587, .known 509),
  (800, .known 507), (800, .known 479), (700, .fixed 475 true)]

def nineOuterRepairCase111_1 : NineOuterCase nineOuterRepairShape111 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP111_1 (lpPass_from_nineFast nineOuterRepairShape111 (shapeKnown 9 nineOuterRepairShape111)
    (outerFixed nineOuterRepairShape111 475 none) nineOuterRepairLP111_1 nineOuterRepairMask111 nineOuterRepairMask111OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP111_2 : ShapeLPCombo 9 := [
  (9, .score 0), (5, .score 1), (20, .score 3), (20, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (54, .union 67 25), (117, .union 67 28), (45, .union 83 29),
  (11, .union 88 81), (111, .union 131 74), (9, .union 131 83), (9, .union 146 29), (56, .union 146 81),
  (53, .union 146 137), (46, .union 193 19), (36, .union 193 137), (36, .union 195 30), (59, .union 259 73),
  (6, .union 259 74), (57, .union 259 138), (46, .union 259 200), (30, .union 265 73), (53, .union 265 194),
  (55, .union 267 30), (86, .union 273 266), (16, .union 274 11), (1, .union 274 138), (100, .union 274 194),
  (55, .union 275 195), (81, .union 321 19), (37, .union 321 138), (7, .union 321 265), (82, .union 322 26),
  (31, .union 322 75), (28, .union 322 131), (11, .union 322 280), (15, .union 323 11), (9, .union 323 27),
  (55, .union 323 147), (3, .union 323 273), (46, .union 328 131), (19, .union 336 193), (27, .union 336 259),
  (22, .union 385 81), (55, .union 385 139), (36, .union 385 145), (11, .union 385 152), (4, .union 386 19),
  (31, .union 386 82), (53, .union 386 145), (46, .union 386 208), (18, .union 386 323), (14, .union 387 19),
  (23, .union 387 75), (18, .union 387 82), (24, .union 392 67), (22, .union 392 193), (46, .union 400 11),
  (82, .union 448 11), (9, .union 449 195), (14, .union 450 19), (31, .union 450 266), (1, .union 480 73),
  (68, .union 480 82), (23, .union 480 138), (44, .union 482 387), (900, .known 511), (645, .known 510),
  (714, .known 509), (800, .known 507), (800, .known 479), (624, .fixed 477 true)]

def nineOuterRepairCase111_2 : NineOuterCase nineOuterRepairShape111 where
  d := 477
  a := none
  proof := .leaf nineOuterRepairLP111_2 (lpPass_from_nineFast nineOuterRepairShape111 (shapeKnown 9 nineOuterRepairShape111)
    (outerFixed nineOuterRepairShape111 477 none) nineOuterRepairLP111_2 nineOuterRepairMask111 nineOuterRepairMask111OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP111_3 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (19, .score 3), (15, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (6, .union 30 25), (46, .union 73 29), (33, .union 83 30),
  (52, .union 92 26), (6, .union 92 81), (63, .union 131 88), (41, .union 137 28), (26, .union 145 67),
  (19, .union 146 11), (96, .union 146 67), (9, .union 156 73), (9, .union 156 92), (22, .union 156 147),
  (83, .union 193 25), (48, .union 194 137), (33, .union 195 73), (33, .union 200 194), (31, .union 208 138),
  (11, .union 208 147), (54, .union 259 29), (57, .union 259 138), (30, .union 259 200), (33, .union 265 28),
  (89, .union 266 81), (96, .union 273 11), (56, .union 274 74), (46, .union 274 208), (33, .union 275 152),
  (19, .union 280 67), (30, .union 280 152), (13, .union 280 274), (26, .union 284 19), (22, .union 284 194),
  (19, .union 284 273), (115, .union 321 19), (33, .union 322 74), (56, .union 322 265), (2, .union 322 280),
  (19, .union 323 81), (37, .union 328 26), (26, .union 328 156), (13, .union 336 30), (24, .union 385 322),
  (15, .union 385 323), (76, .union 385 336), (115, .union 386 82), (2, .union 387 81), (31, .union 387 193),
  (52, .union 392 28), (41, .union 400 28), (48, .union 400 30), (89, .union 448 145), (78, .union 480 131),
  (11, .union 480 194), (11, .union 480 392), (900, .known 511), (611, .known 510), (611, .known 509),
  (800, .known 507), (800, .known 479), (478, .fixed 491 true)]

def nineOuterRepairCase111_3 : NineOuterCase nineOuterRepairShape111 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP111_3 (lpPass_from_nineFast nineOuterRepairShape111 (shapeKnown 9 nineOuterRepairShape111)
    (outerFixed nineOuterRepairShape111 491 none) nineOuterRepairLP111_3 nineOuterRepairMask111 nineOuterRepairMask111OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP111_4 : ShapeLPCombo 9 := [
  (9, .score 0), (5, .score 1), (20, .score 3), (20, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (10, .union 67 25), (54, .union 67 26), (25, .union 81 75),
  (42, .union 82 74), (117, .union 131 28), (55, .union 131 29), (44, .union 137 25), (26, .union 137 73),
  (54, .union 146 67), (11, .union 152 137), (45, .union 193 138), (30, .union 194 11), (57, .union 194 81),
  (10, .union 200 193), (36, .union 200 195), (28, .union 259 26), (74, .union 259 30), (89, .union 259 145),
  (5, .union 259 146), (29, .union 266 75), (55, .union 266 83), (9, .union 267 195), (6, .union 273 81),
  (65, .union 273 194), (34, .union 274 67), (11, .union 274 88), (72, .union 274 138), (1, .union 275 30),
  (54, .union 275 195), (11, .union 280 67), (78, .union 321 19), (17, .union 321 208), (9, .union 322 27),
  (8, .union 322 137), (58, .union 322 146), (55, .union 322 147), (23, .union 322 193), (55, .union 323 139),
  (1, .union 328 195), (45, .union 328 323), (17, .union 336 30), (30, .union 336 321), (75, .union 385 74),
  (13, .union 385 208), (36, .union 385 265), (33, .union 386 67), (50, .union 386 73), (53, .union 386 265),
  (17, .union 386 273), (13, .union 387 73), (75, .union 387 82), (12, .union 387 266), (46, .union 392 11),
  (46, .union 400 193), (82, .union 448 11), (9, .union 449 19), (45, .union 450 267), (1, .union 480 11),
  (73, .union 480 19), (17, .union 480 208), (23, .union 482 131), (21, .union 482 266), (900, .known 511),
  (645, .known 510), (714, .known 509), (800, .known 507), (800, .known 479), (624, .fixed 505 true)]

def nineOuterRepairCase111_4 : NineOuterCase nineOuterRepairShape111 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP111_4 (lpPass_from_nineFast nineOuterRepairShape111 (shapeKnown 9 nineOuterRepairShape111)
    (outerFixed nineOuterRepairShape111 505 none) nineOuterRepairLP111_4 nineOuterRepairMask111 nineOuterRepairMask111OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP111_5 : ShapeLPCombo 9 := [
  (4, .score 0), (4, .score 1), (20, .score 3), (20, .score 4), (17, .score 6),
  (17, .score 7), (17, .score 8), (89, .union 67 26), (44, .union 67 31), (36, .union 74 25),
  (67, .union 74 29), (33, .union 83 29), (119, .union 131 28), (7, .union 131 74), (72, .union 131 81),
  (26, .union 137 73), (106, .union 138 19), (19, .union 146 31), (63, .union 146 73), (27, .union 146 82),
  (19, .union 147 11), (18, .union 147 30), (27, .union 193 81), (21, .union 200 194), (20, .union 208 131),
  (53, .union 259 25), (67, .union 259 30), (29, .union 259 82), (54, .union 259 83), (5, .union 259 138),
  (12, .union 259 195), (84, .union 265 193), (50, .union 266 147), (19, .union 266 193), (12, .union 266 194),
  (63, .union 267 195), (98, .union 273 194), (8, .union 274 11), (15, .union 274 30), (27, .union 274 82),
  (29, .union 274 266), (10, .union 275 81), (13, .union 275 139), (39, .union 275 195), (25, .union 275 267),
  (91, .union 321 11), (13, .union 321 137), (26, .union 321 265), (21, .union 322 27), (109, .union 322 145),
  (39, .union 323 27), (75, .union 323 139), (18, .union 328 137), (3, .union 328 274), (20, .union 336 11),
  (93, .union 385 19), (26, .union 385 137), (12, .union 385 273), (60, .union 386 11), (47, .union 386 67),
  (23, .union 386 274), (88, .union 387 75), (26, .union 387 137), (21, .union 392 73), (5, .union 400 274),
  (26, .union 448 82), (16, .union 448 400), (39, .union 480 67), (900, .known 511), (726, .known 510),
  (726, .known 509), (800, .known 507), (800, .known 479), (569, .fixed 508 true)]

def nineOuterRepairCase111_5 : NineOuterCase nineOuterRepairShape111 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP111_5 (lpPass_from_nineFast nineOuterRepairShape111 (shapeKnown 9 nineOuterRepairShape111)
    (outerFixed nineOuterRepairShape111 508 none) nineOuterRepairLP111_5 nineOuterRepairMask111 nineOuterRepairMask111OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
