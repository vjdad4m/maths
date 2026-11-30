import CardinalityNineOuterRepair137Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP137_12 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (10, .score 3), (15, .score 6),
  (15, .score 7), (15, .score 8), (120, .union 73 22), (9, .union 75 23), (45, .union 84 67),
  (58, .union 85 30), (3, .union 86 23), (11, .union 86 31), (48, .union 131 21), (41, .union 131 84),
  (104, .union 137 84), (15, .union 137 92), (10, .union 148 67), (11, .union 148 92), (100, .union 150 29),
  (97, .union 156 23), (38, .union 193 22), (44, .union 193 28), (23, .union 194 28), (59, .union 194 148),
  (39, .union 200 29), (89, .union 259 28), (26, .union 265 30), (93, .union 265 148), (21, .union 266 86),
  (13, .union 266 200), (9, .union 267 29), (8, .union 276 74), (63, .union 276 138), (3, .union 276 149),
  (11, .union 276 156), (60, .union 276 200), (34, .union 276 212), (65, .union 277 86), (16, .union 277 148),
  (19, .union 277 156), (3, .union 278 92), (12, .union 278 156), (57, .union 278 212), (42, .union 284 85),
  (97, .union 284 149), (59, .union 321 21), (23, .union 321 266), (82, .union 322 92), (45, .union 328 11),
  (57, .union 328 138), (11, .union 328 276), (62, .union 340 266), (29, .union 340 278), (82, .union 385 11),
  (73, .union 386 28), (9, .union 386 139), (1, .union 392 21), (111, .union 392 74), (63, .union 404 30),
  (28, .union 404 92), (40, .union 448 22), (2, .union 448 30), (33, .union 448 67), (96, .union 459 7),
  (127, .union 459 13), (127, .union 459 14), (18, .union 459 15), (197, .union 459 19), (228, .union 459 25),
  (228, .union 459 26), (148, .union 459 27), (89, .union 459 69), (89, .union 459 70), (120, .union 459 76),
  (9, .union 459 77), (9, .union 459 78), (190, .union 459 81), (190, .union 459 82), (100, .union 459 83),
  (221, .union 459 88), (139, .union 459 89), (139, .union 459 90), (89, .union 459 133), (89, .union 459 134),
  (120, .union 459 140), (9, .union 459 141), (9, .union 459 142), (190, .union 459 145), (190, .union 459 146),
  (100, .union 459 147), (221, .union 459 152), (139, .union 459 153), (139, .union 459 154), (82, .union 459 196),
  (183, .union 459 208), (91, .union 459 209), (91, .union 459 210), (130, .union 459 216), (89, .union 459 261),
  (89, .union 459 262), (120, .union 459 268), (9, .union 459 269), (9, .union 459 270), (190, .union 459 273),
  (190, .union 459 274), (100, .union 459 275), (221, .union 459 280), (139, .union 459 281), (139, .union 459 282),
  (82, .union 459 324), (183, .union 459 336), (91, .union 459 337), (91, .union 459 338), (130, .union 459 344),
  (82, .union 459 388), (183, .union 459 400), (91, .union 459 401), (91, .union 459 402), (130, .union 459 408),
  (82, .union 464 459), (483, .union 480 459), (89, .union 496 21), (900, .known 511), (554, .known 510),
  (554, .known 509), (554, .known 507), (628, .known 503), (800, .known 495), (800, .known 479),
  (859, .fixed 463 false), (4827, .fixed 475 false), (548, .fixed 487 true), (7764, .fixed 459 true)]

def nineOuterRepairCase137_12 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 459)
  proof := .leaf nineOuterRepairLP137_12 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 459)) nineOuterRepairLP137_12 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_13 : ShapeLPCombo 9 := [
  (11, .score 0), (7, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (17, .score 6), (17, .score 7), (17, .score 8), (47, .union 71 30), (5, .union 73 14),
  (37, .union 78 23), (63, .union 78 31), (5, .union 81 7), (49, .union 135 71), (47, .union 135 73),
  (5, .union 137 15), (44, .union 137 22), (39, .union 142 89), (5, .union 145 7), (37, .union 145 30),
  (53, .union 145 70), (74, .union 150 86), (122, .union 152 81), (66, .union 153 23), (82, .union 193 22),
  (34, .union 198 30), (85, .union 200 22), (22, .union 208 7), (15, .union 208 23), (48, .union 208 30),
  (4, .union 216 7), (5, .union 262 23), (137, .union 262 88), (18, .union 262 145), (55, .union 263 137),
  (26, .union 263 150), (14, .union 263 152), (5, .union 265 14), (107, .union 265 70), (21, .union 265 145),
  (30, .union 270 25), (26, .union 270 86), (36, .union 270 134), (8, .union 270 142), (106, .union 273 14),
  (27, .union 273 73), (54, .union 278 73), (19, .union 278 89), (27, .union 278 142), (6, .union 280 81),
  (7, .union 280 89), (123, .union 280 134), (11, .union 281 15), (29, .union 281 137), (26, .union 281 142),
  (82, .union 321 25), (34, .union 326 15), (77, .union 328 15), (8, .union 328 31), (85, .union 336 7),
  (4, .union 344 31), (9, .union 385 14), (73, .union 385 25), (34, .union 390 23), (85, .union 392 7),
  (85, .union 400 14), (4, .union 408 23), (34, .union 448 15), (208, .union 473 11), (184, .union 473 13),
  (208, .union 473 19), (184, .union 473 21), (211, .union 473 26), (162, .union 473 27), (188, .union 473 28),
  (132, .union 473 29), (156, .union 473 67), (133, .union 473 69), (160, .union 473 74), (96, .union 473 75),
  (137, .union 473 76), (66, .union 473 77), (160, .union 473 82), (96, .union 473 83), (137, .union 473 84),
  (66, .union 473 85), (100, .union 473 90), (70, .union 473 92), (156, .union 473 131), (133, .union 473 133),
  (160, .union 473 138), (96, .union 473 139), (137, .union 473 140), (66, .union 473 141), (160, .union 473 146),
  (96, .union 473 147), (137, .union 473 148), (66, .union 473 149), (100, .union 473 154), (70, .union 473 156),
  (108, .union 473 194), (30, .union 473 195), (85, .union 473 196), (34, .union 473 202), (4, .union 473 204),
  (34, .union 473 210), (4, .union 473 212), (156, .union 473 259), (133, .union 473 261), (160, .union 473 266),
  (96, .union 473 267), (137, .union 473 268), (66, .union 473 269), (160, .union 473 274), (96, .union 473 275),
  (137, .union 473 276), (66, .union 473 277), (100, .union 473 282), (70, .union 473 284), (108, .union 473 322),
  (30, .union 473 323), (85, .union 473 324), (34, .union 473 330), (4, .union 473 332), (34, .union 473 338),
  (4, .union 473 340), (108, .union 473 386), (30, .union 473 387), (85, .union 473 388), (34, .union 473 394),
  (4, .union 473 396), (34, .union 473 402), (4, .union 473 404), (446, .union 480 473), (900, .known 511),
  (620, .known 510), (684, .known 509), (628, .known 507), (628, .known 503), (628, .known 495),
  (800, .known 479), (3157, .fixed 475 false), (2199, .fixed 477 false), (397, .fixed 487 true), (7328, .fixed 473 true)]

def nineOuterRepairCase137_13 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 473)
  proof := .leaf nineOuterRepairLP137_13 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 473)) nineOuterRepairLP137_13 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_14 : ShapeLPCombo 9 := [
  (11, .score 0), (15, .score 1), (15, .score 2), (4, .score 3), (10, .score 4),
  (15, .score 6), (15, .score 7), (15, .score 8), (14, .union 73 22), (7, .union 73 26),
  (58, .union 73 70), (51, .union 82 28), (42, .union 83 15), (12, .union 84 27), (100, .union 90 29),
  (19, .union 134 21), (7, .union 137 26), (7, .union 137 28), (28, .union 137 70), (68, .union 137 82),
  (58, .union 137 134), (6, .union 142 86), (51, .union 146 28), (54, .union 146 73), (42, .union 147 15),
  (6, .union 150 21), (47, .union 154 23), (36, .union 154 92), (42, .union 156 27), (58, .union 156 78),
  (91, .union 193 21), (109, .union 200 22), (35, .union 200 26), (12, .union 200 148), (54, .union 262 73),
  (37, .union 262 148), (51, .union 265 7), (25, .union 265 30), (107, .union 265 84), (9, .union 265 134),
  (64, .union 270 92), (2, .union 274 7), (71, .union 274 148), (47, .union 275 30), (44, .union 276 26),
  (19, .union 276 137), (17, .union 276 154), (33, .union 277 30), (14, .union 277 146), (12, .union 278 21),
  (24, .union 282 29), (17, .union 284 15), (42, .union 284 85), (42, .union 284 149), (6, .union 284 263),
  (66, .union 321 7), (48, .union 321 28), (65, .union 328 201), (51, .union 328 274), (44, .union 328 276),
  (12, .union 329 29), (82, .union 329 282), (6, .union 338 201), (6, .union 340 201), (114, .union 385 14),
  (69, .union 392 19), (51, .union 392 26), (40, .union 392 28), (88, .union 393 27), (6, .union 393 29),
  (6, .union 402 201), (6, .union 404 201), (82, .union 448 19), (53, .union 456 142), (50, .union 480 14),
  (23, .union 480 21), (18, .union 480 193), (53, .union 488 26), (192, .union 489 11), (192, .union 489 13),
  (224, .union 489 25), (114, .union 489 67), (114, .union 489 69), (160, .union 489 74), (94, .union 489 75),
  (160, .union 489 76), (94, .union 489 77), (146, .union 489 81), (192, .union 489 88), (136, .union 489 89),
  (114, .union 489 131), (114, .union 489 133), (160, .union 489 138), (94, .union 489 139), (160, .union 489 140),
  (94, .union 489 141), (146, .union 489 145), (192, .union 489 152), (136, .union 489 153), (82, .union 489 194),
  (82, .union 489 196), (53, .union 489 202), (53, .union 489 204), (114, .union 489 208), (36, .union 489 209),
  (94, .union 489 216), (119, .union 489 259), (119, .union 489 261), (164, .union 489 266), (100, .union 489 267),
  (164, .union 489 268), (100, .union 489 269), (151, .union 489 273), (196, .union 489 280), (142, .union 489 281),
  (86, .union 489 322), (86, .union 489 324), (58, .union 489 330), (58, .union 489 332), (119, .union 489 336),
  (42, .union 489 337), (100, .union 489 344), (86, .union 489 386), (86, .union 489 388), (58, .union 489 394),
  (58, .union 489 396), (119, .union 489 400), (42, .union 489 401), (100, .union 489 408), (900, .known 511),
  (617, .known 510), (550, .known 509), (550, .known 507), (728, .known 503), (628, .known 495),
  (800, .known 479), (485, .fixed 487 true), (1407, .fixed 491 false), (1407, .fixed 493 false), (2168, .fixed 505 false),
  (5981, .fixed 489 true)]

def nineOuterRepairCase137_14 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 489)
  proof := .leaf nineOuterRepairLP137_14 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 489)) nineOuterRepairLP137_14 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_15 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (6, .score 3), (6, .score 4),
  (16, .score 6), (16, .score 7), (16, .score 8), (78, .union 69 22), (33, .union 77 31),
  (32, .union 78 75), (19, .union 83 14), (36, .union 85 14), (27, .union 85 15), (64, .union 86 15),
  (1, .union 131 88), (103, .union 133 88), (65, .union 134 21), (11, .union 134 23), (64, .union 139 29),
  (39, .union 141 27), (34, .union 142 7), (30, .union 142 88), (32, .union 147 78), (30, .union 147 88),
  (20, .union 150 13), (10, .union 150 29), (32, .union 150 75), (2, .union 150 147), (11, .union 152 7),
  (25, .union 152 69), (131, .union 200 19), (26, .union 208 13), (96, .union 208 22), (100, .union 216 30),
  (103, .union 259 152), (42, .union 261 19), (16, .union 261 23), (35, .union 261 152), (10, .union 261 208),
  (15, .union 262 27), (27, .union 262 70), (27, .union 262 134), (30, .union 267 77), (33, .union 267 262),
  (26, .union 269 14), (37, .union 269 30), (64, .union 270 23), (64, .union 275 14), (19, .union 277 7),
  (44, .union 277 83), (64, .union 278 149), (76, .union 280 70), (102, .union 280 131), (24, .union 280 141),
  (93, .union 328 13), (21, .union 328 21), (17, .union 328 30), (103, .union 336 67), (28, .union 336 152),
  (100, .union 344 27), (96, .union 392 11), (35, .union 392 13), (14, .union 400 11), (88, .union 400 21),
  (29, .union 400 88), (19, .union 408 14), (81, .union 408 29), (61, .union 448 7), (9, .union 456 88),
  (9, .union 464 14), (64, .union 480 11), (223, .union 504 25), (223, .union 504 26), (223, .union 504 28),
  (153, .union 504 73), (153, .union 504 74), (153, .union 504 76), (153, .union 504 81), (153, .union 504 82),
  (153, .union 504 84), (127, .union 504 89), (127, .union 504 90), (127, .union 504 92), (153, .union 504 137),
  (153, .union 504 138), (153, .union 504 140), (153, .union 504 145), (153, .union 504 146), (153, .union 504 148),
  (127, .union 504 153), (127, .union 504 154), (127, .union 504 156), (82, .union 504 193), (82, .union 504 194),
  (82, .union 504 196), (36, .union 504 201), (36, .union 504 202), (36, .union 504 204), (36, .union 504 209),
  (36, .union 504 210), (36, .union 504 212), (153, .union 504 265), (153, .union 504 266), (153, .union 504 268),
  (153, .union 504 273), (153, .union 504 274), (153, .union 504 276), (127, .union 504 281), (127, .union 504 282),
  (127, .union 504 284), (82, .union 504 321), (82, .union 504 322), (82, .union 504 324), (36, .union 504 329),
  (36, .union 504 330), (36, .union 504 332), (36, .union 504 337), (36, .union 504 338), (36, .union 504 340),
  (82, .union 504 385), (82, .union 504 386), (82, .union 504 388), (36, .union 504 393), (36, .union 504 394),
  (36, .union 504 396), (36, .union 504 401), (36, .union 504 402), (36, .union 504 404), (900, .known 511),
  (577, .known 510), (577, .known 509), (577, .known 507), (697, .known 503), (697, .known 495),
  (800, .known 479), (518, .fixed 487 true), (1678, .fixed 505 false), (1678, .fixed 506 false), (1678, .fixed 508 false),
  (6039, .fixed 504 true)]

def nineOuterRepairCase137_15 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 504)
  proof := .leaf nineOuterRepairLP137_15 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 504)) nineOuterRepairLP137_15 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
