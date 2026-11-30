import CardinalityNineOuterRepair137Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP137_6 : ShapeLPCombo 9 := [
  (108, .score 0), (108, .score 1), (108, .score 2), (108, .score 3), (59, .score 4),
  (170, .score 6), (170, .score 7), (170, .score 8), (382, .union 67 13), (72, .union 67 26),
  (72, .union 69 28), (223, .union 70 11), (542, .union 73 22), (72, .union 74 30), (564, .union 75 29),
  (72, .union 83 7), (469, .union 84 11), (605, .union 131 15), (72, .union 131 21), (378, .union 131 73),
  (247, .union 131 82), (848, .union 133 26), (454, .union 133 76), (287, .union 134 81), (797, .union 134 88),
  (111, .union 135 77), (452, .union 135 84), (761, .union 137 81), (72, .union 138 28), (564, .union 138 71),
  (181, .union 138 77), (325, .union 138 81), (72, .union 140 21), (608, .union 140 69), (564, .union 141 83),
  (564, .union 142 29), (523, .union 145 74), (239, .union 145 92), (72, .union 146 11), (47, .union 146 89),
  (75, .union 147 29), (164, .union 147 84), (339, .union 148 70), (47, .union 149 83), (953, .union 149 89),
  (281, .union 150 73), (719, .union 150 90), (761, .union 152 82), (87, .union 153 14), (281, .union 153 90),
  (864, .union 193 22), (864, .union 194 25), (232, .union 196 13), (422, .union 196 22), (138, .union 196 23),
  (72, .union 196 28), (864, .union 200 21), (514, .union 208 19), (689, .union 208 28), (348, .union 209 27),
  (88, .union 209 31), (436, .union 210 21), (436, .union 212 30), (436, .union 216 30), (280, .union 259 76),
  (467, .union 259 84), (218, .union 259 134), (337, .union 259 152), (41, .union 261 15), (538, .union 261 26),
  (634, .union 261 82), (89, .union 261 154), (271, .union 262 77), (270, .union 262 140), (761, .union 262 146),
  (564, .union 263 139), (1303, .union 265 148), (268, .union 266 81), (1000, .union 266 85), (34, .union 266 88),
  (72, .union 267 27), (492, .union 267 78), (849, .union 268 67), (454, .union 268 145), (564, .union 269 14),
  (403, .union 270 86), (160, .union 270 138), (62, .union 273 22), (707, .union 273 74), (111, .union 273 137),
  (761, .union 273 146), (10, .union 274 7), (568, .union 274 76), (90, .union 274 84), (431, .union 274 137),
  (544, .union 274 152), (332, .union 275 15), (316, .union 275 30), (353, .union 275 140), (482, .union 276 70),
  (102, .union 276 73), (426, .union 276 145), (632, .union 276 153), (190, .union 277 86), (810, .union 277 88),
  (149, .union 278 15), (851, .union 278 154), (623, .union 280 69), (258, .union 280 70), (761, .union 280 92),
  (239, .union 281 31), (761, .union 281 147), (72, .union 282 30), (72, .union 282 78), (407, .union 282 86),
  (449, .union 282 156), (72, .union 284 29), (317, .union 284 83), (60, .union 284 154), (551, .union 284 156),
  (157, .union 321 19), (301, .union 321 21), (117, .union 321 23), (289, .union 321 29), (263, .union 322 13),
  (311, .union 322 28), (290, .union 322 31), (108, .union 324 19), (190, .union 324 22), (566, .union 324 25),
  (864, .union 328 7), (977, .union 336 11), (226, .union 336 14), (436, .union 337 27), (436, .union 338 23),
  (436, .union 340 23), (436, .union 344 7), (864, .union 385 13), (864, .union 386 28), (864, .union 388 19),
  (864, .union 392 14), (335, .union 400 21), (650, .union 400 25), (218, .union 400 26), (436, .union 401 23),
  (436, .union 402 27), (436, .union 404 19), (271, .union 408 27), (165, .union 408 30), (359, .union 448 7),
  (66, .union 448 30), (404, .union 480 26), (9000, .known 511), (6171, .known 510), (6171, .known 509),
  (6171, .known 507), (6171, .known 503), (6995, .known 495), (8000, .known 479), (6113, .fixed 463 true),
  (3203, .fixed 467 true)]

def nineOuterRepairCase137_6 : NineOuterCase nineOuterRepairShape137 where
  d := 463
  a := (some 467)
  proof := .leaf nineOuterRepairLP137_6 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 463 (some 467)) nineOuterRepairLP137_6 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_7 : ShapeLPCombo 9 := [
  (7, .score 0), (7, .score 1), (14, .score 2), (14, .score 3), (10, .score 4),
  (16, .score 6), (16, .score 7), (16, .score 8), (2, .union 77 21), (11, .union 78 27),
  (71, .union 84 25), (33, .union 85 30), (14, .union 85 31), (75, .union 86 15), (73, .union 88 22),
  (57, .union 89 30), (107, .union 131 28), (50, .union 131 84), (13, .union 140 15), (71, .union 140 25),
  (10, .union 140 67), (2, .union 141 25), (9, .union 141 89), (29, .union 141 131), (33, .union 142 29),
  (5, .union 142 31), (46, .union 150 29), (30, .union 150 78), (28, .union 152 22), (31, .union 153 77),
  (44, .union 153 90), (16, .union 156 26), (104, .union 193 13), (24, .union 193 27), (94, .union 194 21),
  (34, .union 194 22), (27, .union 195 25), (28, .union 195 85), (2, .union 195 142), (43, .union 259 13),
  (48, .union 259 88), (3, .union 259 92), (93, .union 259 152), (8, .union 268 22), (86, .union 268 27),
  (14, .union 269 27), (26, .union 269 28), (31, .union 270 90), (9, .union 270 154), (65, .union 276 26),
  (56, .union 276 67), (66, .union 278 154), (121, .union 280 67), (75, .union 281 149), (75, .union 282 23),
  (16, .union 284 27), (87, .union 321 14), (14, .union 321 21), (28, .union 321 195), (7, .union 322 26),
  (121, .union 322 148), (2, .union 323 15), (75, .union 323 23), (7, .union 323 77), (12, .union 329 29),
  (13, .union 329 92), (34, .union 385 14), (94, .union 385 76), (36, .union 386 22), (92, .union 386 26),
  (75, .union 387 277), (9, .union 387 278), (6, .union 390 13), (25, .union 394 15), (70, .union 448 21),
  (9, .union 449 89), (9, .union 450 25), (32, .union 480 14), (25, .union 480 197), (19, .union 480 390),
  (199, .union 483 7), (199, .union 483 11), (226, .union 483 19), (140, .union 483 69), (140, .union 483 70),
  (100, .union 483 71), (140, .union 483 73), (140, .union 483 74), (100, .union 483 75), (168, .union 483 81),
  (168, .union 483 82), (135, .union 483 83), (140, .union 483 133), (140, .union 483 134), (100, .union 483 135),
  (140, .union 483 137), (140, .union 483 138), (100, .union 483 139), (168, .union 483 145), (168, .union 483 146),
  (135, .union 483 147), (82, .union 483 196), (25, .union 483 198), (82, .union 483 200), (25, .union 483 201),
  (25, .union 483 202), (109, .union 483 208), (60, .union 483 209), (60, .union 483 210), (140, .union 483 261),
  (140, .union 483 262), (100, .union 483 263), (140, .union 483 265), (140, .union 483 266), (100, .union 483 267),
  (168, .union 483 273), (168, .union 483 274), (135, .union 483 275), (82, .union 483 324), (25, .union 483 325),
  (25, .union 483 326), (82, .union 483 328), (25, .union 483 330), (109, .union 483 336), (60, .union 483 337),
  (60, .union 483 338), (82, .union 483 388), (25, .union 483 389), (82, .union 483 392), (25, .union 483 393),
  (109, .union 483 400), (60, .union 483 401), (60, .union 483 402), (900, .known 511), (675, .known 510),
  (675, .known 509), (562, .known 507), (562, .known 503), (628, .known 495), (800, .known 479),
  (548, .fixed 463 true), (1347, .fixed 487 false), (1347, .fixed 491 false), (2043, .fixed 499 false), (5799, .fixed 483 true)]

def nineOuterRepairCase137_7 : NineOuterCase nineOuterRepairShape137 where
  d := 463
  a := (some 483)
  proof := .leaf nineOuterRepairLP137_7 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 463 (some 483)) nineOuterRepairLP137_7 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_8 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (13, .score 3), (1, .score 4),
  (15, .score 6), (15, .score 7), (15, .score 8), (19, .union 74 27), (68, .union 76 27),
  (19, .union 81 28), (61, .union 81 30), (19, .union 86 81), (15, .union 92 15), (62, .union 92 23),
  (19, .union 92 26), (20, .union 140 7), (19, .union 140 22), (19, .union 145 7), (28, .union 145 14),
  (19, .union 145 26), (19, .union 145 28), (89, .union 145 86), (115, .union 156 90), (94, .union 193 28),
  (117, .union 208 11), (37, .union 208 28), (7, .union 208 86), (100, .union 209 29), (19, .union 262 23),
  (19, .union 262 26), (43, .union 262 27), (10, .union 262 81), (15, .union 262 134), (69, .union 266 70),
  (15, .union 266 138), (22, .union 266 208), (37, .union 268 70), (54, .union 268 81), (15, .union 268 140),
  (19, .union 273 13), (19, .union 273 26), (90, .union 273 134), (68, .union 273 138), (30, .union 278 154),
  (50, .union 282 23), (14, .union 282 92), (52, .union 282 140), (30, .union 284 150), (85, .union 284 154),
  (9, .union 321 13), (84, .union 321 22), (55, .union 336 7), (37, .union 336 22), (31, .union 336 26),
  (37, .union 336 76), (23, .union 336 138), (22, .union 337 145), (78, .union 337 278), (87, .union 385 74),
  (7, .union 385 278), (23, .union 400 7), (89, .union 400 13), (37, .union 400 28), (34, .union 400 81),
  (30, .union 401 29), (70, .union 401 30), (82, .union 448 26), (85, .union 464 150), (89, .union 480 14),
  (2, .union 480 28), (67, .union 496 22), (20, .union 496 26), (6, .union 496 92), (207, .union 497 19),
  (207, .union 497 21), (207, .union 497 25), (105, .union 497 67), (105, .union 497 69), (105, .union 497 73),
  (195, .union 497 82), (115, .union 497 83), (195, .union 497 84), (115, .union 497 85), (195, .union 497 88),
  (115, .union 497 89), (105, .union 497 131), (105, .union 497 133), (105, .union 497 137), (195, .union 497 146),
  (115, .union 497 147), (195, .union 497 148), (115, .union 497 149), (195, .union 497 152), (115, .union 497 153),
  (94, .union 497 194), (94, .union 497 196), (94, .union 497 200), (100, .union 497 210), (100, .union 497 212),
  (100, .union 497 216), (105, .union 497 259), (105, .union 497 261), (105, .union 497 265), (195, .union 497 274),
  (115, .union 497 275), (195, .union 497 276), (115, .union 497 277), (195, .union 497 280), (115, .union 497 281),
  (94, .union 497 322), (94, .union 497 324), (94, .union 497 328), (100, .union 497 338), (100, .union 497 340),
  (100, .union 497 344), (94, .union 497 386), (94, .union 497 388), (94, .union 497 392), (100, .union 497 402),
  (100, .union 497 404), (100, .union 497 408), (900, .known 511), (571, .known 510), (571, .known 509),
  (571, .known 507), (571, .known 503), (789, .known 495), (800, .known 479), (690, .fixed 463 true),
  (1738, .fixed 499 false), (1738, .fixed 501 false), (1738, .fixed 505 false), (6177, .fixed 497 true)]

def nineOuterRepairCase137_8 : NineOuterCase nineOuterRepairShape137 where
  d := 463
  a := (some 497)
  proof := .leaf nineOuterRepairLP137_8 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 463 (some 497)) nineOuterRepairLP137_8 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_9 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (10, .score 3), (10, .score 4),
  (23, .score 6), (11, .score 7), (11, .score 8), (12, .union 67 7), (70, .union 67 13),
  (77, .union 69 22), (1, .union 69 25), (82, .union 70 26), (68, .union 73 19), (23, .union 73 26),
  (28, .union 74 22), (60, .union 81 7), (5, .union 81 13), (35, .union 84 29), (19, .union 88 11),
  (77, .union 88 29), (5, .union 88 69), (12, .union 89 26), (12, .union 92 26), (15, .union 131 14),
  (15, .union 131 23), (68, .union 131 28), (56, .union 131 84), (63, .union 133 74), (5, .union 133 76),
  (91, .union 133 82), (90, .union 134 25), (169, .union 137 95), (169, .union 138 95), (169, .union 140 95),
  (100, .union 142 95), (169, .union 145 95), (169, .union 146 95), (3, .union 147 81), (12, .union 147 90),
  (169, .union 148 95), (100, .union 150 95), (178, .union 152 95), (112, .union 153 95), (112, .union 154 95),
  (112, .union 156 95), (82, .union 193 95), (82, .union 194 95), (82, .union 196 95), (91, .union 200 95),
  (91, .union 208 95), (12, .union 216 95), (160, .union 259 95), (160, .union 261 95), (160, .union 262 95),
  (169, .union 265 95), (169, .union 266 95), (100, .union 267 95), (169, .union 268 95), (100, .union 269 95),
  (100, .union 270 95), (169, .union 273 95), (169, .union 274 95), (100, .union 275 95), (169, .union 276 95),
  (100, .union 277 95), (100, .union 278 95), (178, .union 280 95), (112, .union 281 95), (112, .union 282 95),
  (112, .union 284 95), (82, .union 321 95), (63, .union 322 263), (82, .union 324 147), (86, .union 328 21),
  (5, .union 328 28), (91, .union 336 11), (12, .union 344 26), (67, .union 385 14), (49, .union 385 22),
  (26, .union 385 26), (18, .union 385 28), (15, .union 386 11), (15, .union 386 14), (6, .union 386 19),
  (74, .union 386 28), (38, .union 386 149), (12, .union 386 322), (18, .union 387 15), (24, .union 387 30),
  (45, .union 387 141), (30, .union 388 7), (11, .union 388 26), (112, .union 388 27), (6, .union 388 322),
  (88, .union 389 30), (88, .union 390 25), (83, .union 392 21), (86, .union 392 76), (80, .union 393 23),
  (15, .union 393 141), (5, .union 393 263), (23, .union 394 81), (40, .union 394 141), (5, .union 394 149),
  (95, .union 396 19), (5, .union 396 23), (73, .union 400 14), (82, .union 400 15), (15, .union 400 22),
  (32, .union 401 11), (65, .union 401 139), (3, .union 401 147), (94, .union 402 13), (6, .union 402 131),
  (12, .union 404 11), (88, .union 404 135), (35, .union 408 139), (57, .union 408 149), (20, .union 408 263),
  (57, .union 448 7), (24, .union 448 134), (14, .union 480 28), (45, .union 480 134), (32, .union 480 394),
  (900, .known 511), (605, .known 510), (605, .known 509), (605, .known 507), (628, .known 503),
  (628, .known 495), (800, .known 479), (1641, .fixed 223 false), (2161, .fixed 351 false), (343, .fixed 415 false),
  (397, .fixed 487 true), (5161, .fixed 95 true)]

def nineOuterRepairCase137_9 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 95)
  proof := .leaf nineOuterRepairLP137_9 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 95)) nineOuterRepairLP137_9 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_10 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (12, .score 3), (16, .score 6),
  (16, .score 7), (16, .score 8), (77, .union 73 7), (47, .union 74 7), (20, .union 74 13),
  (41, .union 131 13), (21, .union 133 11), (82, .union 133 14), (42, .union 137 74), (27, .union 193 131),
  (22, .union 193 134), (27, .union 194 134), (55, .union 194 137), (13, .union 196 137), (69, .union 196 138),
  (18, .union 200 138), (216, .union 207 19), (216, .union 207 21), (216, .union 207 22), (145, .union 207 23),
  (223, .union 207 25), (223, .union 207 26), (155, .union 207 27), (223, .union 207 28), (155, .union 207 29),
  (155, .union 207 30), (33, .union 207 31), (195, .union 207 81), (195, .union 207 82), (118, .union 207 83),
  (195, .union 207 84), (118, .union 207 85), (118, .union 207 86), (202, .union 207 88), (127, .union 207 89),
  (127, .union 207 90), (127, .union 207 92), (195, .union 207 145), (195, .union 207 146), (118, .union 207 147),
  (195, .union 207 148), (118, .union 207 149), (118, .union 207 150), (202, .union 207 152), (127, .union 207 153),
  (127, .union 207 154), (127, .union 207 156), (174, .union 208 207), (91, .union 209 207), (91, .union 210 207),
  (91, .union 212 207), (100, .union 216 207), (103, .union 259 207), (103, .union 261 207), (103, .union 262 207),
  (110, .union 265 207), (110, .union 266 207), (9, .union 267 207), (110, .union 268 207), (9, .union 269 207),
  (9, .union 270 207), (33, .union 273 73), (23, .union 273 138), (77, .union 273 140), (62, .union 273 200),
  (7, .union 274 13), (69, .union 274 69), (34, .union 274 131), (10, .union 274 193), (9, .union 274 200),
  (103, .union 276 67), (44, .union 276 70), (36, .union 277 15), (9, .union 277 77), (59, .union 280 70),
  (39, .union 280 134), (33, .union 280 140), (23, .union 280 193), (118, .union 281 278), (34, .union 284 69),
  (9, .union 284 78), (19, .union 284 275), (82, .union 321 207), (82, .union 322 207), (82, .union 324 207),
  (89, .union 328 207), (111, .union 336 11), (63, .union 336 13), (90, .union 337 282), (9, .union 338 75),
  (47, .union 338 284), (33, .union 340 280), (9, .union 344 275), (82, .union 385 207), (82, .union 386 207),
  (82, .union 388 207), (89, .union 392 207), (49, .union 400 14), (110, .union 400 76), (15, .union 400 134),
  (91, .union 401 344), (18, .union 402 276), (15, .union 402 280), (58, .union 402 340), (9, .union 404 141),
  (9, .union 404 142), (73, .union 404 275), (9, .union 408 139), (18, .union 408 275), (73, .union 408 277),
  (1, .union 408 337), (61, .union 448 207), (9, .union 464 281), (37, .union 464 282), (18, .union 464 284),
  (29, .union 480 276), (34, .union 480 338), (67, .union 496 274), (900, .known 511), (577, .known 510),
  (577, .known 509), (577, .known 507), (594, .known 503), (800, .known 495), (800, .known 479),
  (5096, .fixed 223 false), (696, .fixed 463 false), (518, .fixed 487 true), (7339, .fixed 207 true)]

def nineOuterRepairCase137_10 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 207)
  proof := .leaf nineOuterRepairLP137_10 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 207)) nineOuterRepairLP137_10 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_11 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (3, .score 2), (11, .score 3), (11, .score 4),
  (17, .score 6), (17, .score 7), (17, .score 8), (72, .union 73 27), (16, .union 81 26),
  (88, .union 131 25), (34, .union 131 74), (59, .union 138 82), (49, .union 146 81), (49, .union 146 88),
  (17, .union 152 81), (42, .union 152 82), (18, .union 193 19), (64, .union 193 25), (32, .union 194 19),
  (51, .union 208 19), (217, .union 219 7), (217, .union 219 13), (217, .union 219 14), (162, .union 219 15),
  (217, .union 219 21), (217, .union 219 22), (162, .union 219 23), (217, .union 219 28), (162, .union 219 29),
  (162, .union 219 30), (62, .union 219 31), (177, .union 219 69), (177, .union 219 70), (111, .union 219 71),
  (177, .union 219 76), (111, .union 219 77), (111, .union 219 78), (177, .union 219 84), (111, .union 219 85),
  (111, .union 219 86), (111, .union 219 92), (177, .union 219 133), (177, .union 219 134), (111, .union 219 135),
  (177, .union 219 140), (111, .union 219 141), (111, .union 219 142), (177, .union 219 148), (111, .union 219 149),
  (111, .union 219 150), (111, .union 219 156), (138, .union 219 196), (60, .union 219 197), (60, .union 219 198),
  (60, .union 219 204), (60, .union 219 212), (122, .union 259 219), (106, .union 261 26), (72, .union 261 88),
  (122, .union 262 137), (50, .union 262 194), (6, .union 263 145), (23, .union 263 146), (31, .union 263 208),
  (122, .union 265 219), (122, .union 266 219), (40, .union 267 219), (62, .union 268 138), (62, .union 268 152),
  (52, .union 268 200), (22, .union 269 153), (40, .union 270 90), (40, .union 270 154), (122, .union 273 219),
  (122, .union 274 219), (40, .union 275 219), (122, .union 276 67), (56, .union 276 145), (40, .union 277 83),
  (31, .union 277 147), (39, .union 278 81), (1, .union 278 88), (30, .union 278 200), (122, .union 280 219),
  (40, .union 281 219), (40, .union 282 219), (20, .union 284 82), (40, .union 284 89), (51, .union 284 263),
  (82, .union 321 219), (82, .union 322 219), (131, .union 324 11), (7, .union 324 19), (40, .union 325 75),
  (20, .union 325 278), (60, .union 326 269), (82, .union 328 219), (19, .union 332 27), (41, .union 332 277),
  (82, .union 336 219), (60, .union 340 145), (82, .union 385 219), (82, .union 386 219), (50, .union 388 73),
  (88, .union 388 74), (54, .union 389 19), (6, .union 389 262), (1, .union 389 278), (31, .union 390 11),
  (30, .union 390 269), (82, .union 392 219), (40, .union 396 139), (20, .union 396 278), (82, .union 400 219),
  (10, .union 404 25), (18, .union 404 153), (32, .union 404 270), (42, .union 448 219), (9, .union 452 147),
  (40, .union 480 26), (900, .known 511), (607, .known 510), (607, .known 509), (742, .known 507),
  (607, .known 503), (607, .known 495), (800, .known 479), (4703, .fixed 223 false), (936, .fixed 475 false),
  (359, .fixed 487 true), (7067, .fixed 219 true)]

def nineOuterRepairCase137_11 : NineOuterCase nineOuterRepairShape137 where
  d := 487
  a := (some 219)
  proof := .leaf nineOuterRepairLP137_11 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 487 (some 219)) nineOuterRepairLP137_11 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
