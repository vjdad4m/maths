import CardinalityNineOuterRepair137Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP137_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (17, .score 4),
  (13, .score 6), (9, .score 7), (16, .score 8), (51, .union 19 13), (37, .union 29 11),
  (40, .union 193 27), (15, .union 194 11), (15, .union 194 14), (72, .union 194 19), (67, .union 194 28),
  (42, .union 196 25), (15, .union 197 7), (15, .union 197 13), (42, .union 197 14), (10, .union 198 15),
  (40, .union 198 23), (19, .union 200 7), (18, .union 200 15), (74, .union 200 22), (103, .union 208 14),
  (30, .union 208 22), (53, .union 209 201), (47, .union 212 201), (119, .union 259 21), (9, .union 259 197),
  (3, .union 261 11), (19, .union 261 22), (19, .union 261 197), (13, .union 261 210), (40, .union 262 30),
  (37, .union 262 193), (50, .union 262 198), (4, .union 265 21), (59, .union 265 200), (128, .union 266 196),
  (37, .union 267 25), (78, .union 268 11), (50, .union 268 26), (47, .union 269 28), (42, .union 273 13),
  (9, .union 273 26), (40, .union 273 210), (27, .union 274 11), (65, .union 274 265), (45, .union 276 25),
  (47, .union 276 270), (91, .union 280 193), (150, .union 287 67), (150, .union 287 69), (150, .union 287 70),
  (75, .union 287 71), (150, .union 287 73), (150, .union 287 74), (75, .union 287 75), (150, .union 287 76),
  (75, .union 287 77), (75, .union 287 78), (113, .union 287 81), (113, .union 287 82), (28, .union 287 83),
  (113, .union 287 84), (28, .union 287 85), (28, .union 287 86), (113, .union 287 88), (28, .union 287 89),
  (28, .union 287 90), (28, .union 287 92), (179, .union 287 131), (179, .union 287 133), (179, .union 287 134),
  (112, .union 287 135), (179, .union 287 137), (179, .union 287 138), (112, .union 287 139), (179, .union 287 140),
  (112, .union 287 141), (112, .union 287 142), (142, .union 287 145), (142, .union 287 146), (66, .union 287 147),
  (142, .union 287 148), (66, .union 287 149), (66, .union 287 150), (142, .union 287 152), (66, .union 287 153),
  (66, .union 287 154), (66, .union 287 156), (118, .union 321 287), (118, .union 322 287), (34, .union 323 287),
  (118, .union 324 287), (34, .union 325 287), (34, .union 326 287), (118, .union 328 287), (34, .union 329 287),
  (34, .union 330 287), (34, .union 332 287), (82, .union 336 287), (147, .union 385 287), (147, .union 386 287),
  (72, .union 387 287), (147, .union 388 287), (72, .union 389 287), (72, .union 390 287), (147, .union 392 287),
  (72, .union 393 287), (72, .union 394 287), (72, .union 396 287), (111, .union 400 287), (25, .union 401 287),
  (25, .union 402 287), (25, .union 404 287), (25, .union 408 287), (9, .union 448 195), (64, .union 448 202),
  (64, .union 448 204), (6, .union 449 195), (36, .union 449 202), (18, .union 449 204), (60, .union 450 7),
  (60, .union 452 15), (44, .union 456 26), (3, .union 456 29), (12, .union 456 261), (13, .union 464 7),
  (85, .union 480 195), (17, .union 480 204), (7, .union 480 212), (53, .union 480 216), (52, .union 481 13),
  (10, .union 481 267), (15, .union 482 26), (47, .union 482 263), (53, .union 484 7), (9, .union 484 28),
  (62, .union 488 261), (5, .union 496 26), (900, .known 511), (605, .known 510), (605, .known 509),
  (605, .known 507), (605, .known 503), (517, .known 495), (800, .known 479), (461, .fixed 223 true),
  (2008, .fixed 351 false), (3211, .fixed 415 false), (6617, .fixed 287 true)]

def nineOuterRepairCase137_0 : NineOuterCase nineOuterRepairShape137 where
  d := 223
  a := (some 287)
  proof := .leaf nineOuterRepairLP137_0 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 223 (some 287)) nineOuterRepairLP137_0 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_1 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (14, .score 3), (15, .score 6),
  (17, .score 7), (14, .score 8), (90, .union 69 11), (14, .union 70 13), (57, .union 73 7),
  (62, .union 145 14), (33, .union 145 70), (50, .union 145 73), (50, .union 146 70), (9, .union 147 15),
  (23, .union 148 11), (57, .union 148 74), (3, .union 152 14), (14, .union 152 67), (50, .union 152 74),
  (39, .union 152 147), (52, .union 156 147), (9, .union 209 150), (99, .union 259 13), (105, .union 261 76),
  (9, .union 261 153), (39, .union 262 148), (75, .union 262 152), (9, .union 263 70), (39, .union 265 145),
  (66, .union 265 148), (3, .union 266 67), (111, .union 266 208), (9, .union 267 153), (66, .union 268 208),
  (45, .union 321 209), (47, .union 321 268), (9, .union 321 269), (21, .union 322 146), (53, .union 322 150),
  (57, .union 324 7), (12, .union 324 149), (37, .union 324 209), (107, .union 328 146), (209, .union 335 19),
  (209, .union 335 21), (209, .union 335 22), (132, .union 335 23), (209, .union 335 25), (209, .union 335 26),
  (132, .union 335 27), (209, .union 335 28), (132, .union 335 29), (132, .union 335 30), (202, .union 335 81),
  (202, .union 335 82), (123, .union 335 83), (202, .union 335 84), (123, .union 335 85), (123, .union 335 86),
  (202, .union 335 88), (123, .union 335 89), (123, .union 335 90), (123, .union 335 92), (89, .union 335 131),
  (89, .union 335 133), (89, .union 335 134), (89, .union 335 137), (89, .union 335 138), (89, .union 335 140),
  (82, .union 335 193), (82, .union 335 194), (82, .union 335 196), (82, .union 335 200), (209, .union 335 273),
  (209, .union 335 274), (132, .union 335 275), (209, .union 335 276), (132, .union 335 277), (132, .union 335 278),
  (209, .union 335 280), (132, .union 335 281), (132, .union 335 282), (132, .union 335 284), (202, .union 336 335),
  (123, .union 337 335), (123, .union 338 335), (123, .union 340 335), (123, .union 344 335), (89, .union 385 335),
  (89, .union 386 335), (89, .union 388 335), (89, .union 392 335), (48, .union 400 14), (38, .union 400 149),
  (39, .union 400 154), (50, .union 400 216), (9, .union 400 270), (62, .union 401 210), (5, .union 401 321),
  (33, .union 401 322), (16, .union 402 69), (2, .union 402 76), (82, .union 402 153), (61, .union 404 154),
  (30, .union 404 212), (9, .union 404 265), (39, .union 408 150), (61, .union 408 212), (82, .union 448 335),
  (48, .union 464 156), (29, .union 464 210), (14, .union 464 259), (50, .union 480 149), (41, .union 480 216),
  (90, .union 496 67), (7, .union 496 146), (4, .union 496 152), (900, .known 511), (568, .known 510),
  (568, .known 509), (568, .known 507), (568, .known 503), (800, .known 495), (800, .known 479),
  (495, .fixed 223 true), (5204, .fixed 351 false), (598, .fixed 463 false), (7321, .fixed 335 true)]

def nineOuterRepairCase137_1 : NineOuterCase nineOuterRepairShape137 where
  d := 223
  a := (some 335)
  proof := .leaf nineOuterRepairLP137_1 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 223 (some 335)) nineOuterRepairLP137_1 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_2 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (8, .score 3), (8, .score 4),
  (16, .score 6), (16, .score 7), (14, .score 8), (14, .union 67 26), (27, .union 69 25),
  (27, .union 70 28), (12, .union 71 27), (22, .union 88 7), (70, .union 90 29), (100, .union 92 27),
  (17, .union 131 28), (40, .union 133 26), (22, .union 152 27), (81, .union 152 67), (100, .union 153 30),
  (44, .union 193 25), (22, .union 193 69), (70, .union 194 26), (12, .union 194 28), (70, .union 196 88),
  (90, .union 259 28), (20, .union 259 69), (16, .union 259 193), (13, .union 261 67), (63, .union 261 88),
  (50, .union 261 152), (71, .union 262 131), (12, .union 262 135), (31, .union 262 156), (12, .union 262 196),
  (15, .union 263 31), (20, .union 263 134), (67, .union 280 7), (39, .union 280 69), (82, .union 280 70),
  (11, .union 281 131), (69, .union 281 156), (22, .union 282 88), (100, .union 282 89), (30, .union 284 90),
  (69, .union 284 133), (24, .union 284 152), (42, .union 321 281), (10, .union 322 131), (89, .union 322 134),
  (91, .union 324 25), (9, .union 324 216), (30, .union 344 29), (58, .union 344 154), (42, .union 385 25),
  (57, .union 385 216), (57, .union 386 28), (42, .union 386 154), (47, .union 388 7), (8, .union 388 26),
  (6, .union 388 280), (38, .union 388 321), (34, .union 408 29), (35, .union 408 30), (18, .union 408 321),
  (72, .union 448 26), (170, .union 455 11), (170, .union 455 13), (170, .union 455 14), (91, .union 455 15),
  (170, .union 455 19), (170, .union 455 21), (170, .union 455 22), (91, .union 455 23), (143, .union 455 73),
  (143, .union 455 74), (56, .union 455 75), (143, .union 455 76), (56, .union 455 77), (56, .union 455 78),
  (143, .union 455 81), (143, .union 455 82), (56, .union 455 83), (143, .union 455 84), (56, .union 455 85),
  (56, .union 455 86), (143, .union 455 137), (143, .union 455 138), (56, .union 455 139), (143, .union 455 140),
  (56, .union 455 141), (56, .union 455 142), (143, .union 455 145), (143, .union 455 146), (56, .union 455 147),
  (143, .union 455 148), (56, .union 455 149), (56, .union 455 150), (116, .union 455 200), (21, .union 455 201),
  (21, .union 455 202), (21, .union 455 204), (116, .union 455 208), (21, .union 455 209), (21, .union 455 210),
  (21, .union 455 212), (160, .union 455 265), (160, .union 455 266), (79, .union 455 267), (160, .union 455 268),
  (79, .union 455 269), (79, .union 455 270), (160, .union 455 273), (160, .union 455 274), (79, .union 455 275),
  (160, .union 455 276), (79, .union 455 277), (79, .union 455 278), (133, .union 455 328), (44, .union 455 329),
  (44, .union 455 330), (44, .union 455 332), (133, .union 455 336), (44, .union 455 337), (44, .union 455 338),
  (44, .union 455 340), (133, .union 455 392), (44, .union 455 393), (44, .union 455 394), (44, .union 455 396),
  (133, .union 455 400), (44, .union 455 401), (44, .union 455 402), (44, .union 455 404), (9, .union 456 455),
  (9, .union 464 455), (469, .union 480 455), (900, .known 511), (586, .known 510), (586, .known 509),
  (586, .known 507), (669, .known 503), (669, .known 495), (800, .known 479), (491, .fixed 223 true),
  (2646, .fixed 463 false), (2646, .fixed 471 false), (7328, .fixed 455 true)]

def nineOuterRepairCase137_2 : NineOuterCase nineOuterRepairShape137 where
  d := 223
  a := (some 455)
  proof := .leaf nineOuterRepairLP137_2 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 223 (some 455)) nineOuterRepairLP137_2 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_3 : ShapeLPCombo 9 := [
  (6, .score 0), (9, .score 1), (13, .score 2), (13, .score 3), (13, .score 4),
  (16, .score 6), (16, .score 7), (13, .score 8), (1, .union 28 27), (34, .union 67 22),
  (34, .union 67 25), (55, .union 67 29), (41, .union 76 22), (35, .union 76 26), (20, .union 77 21),
  (22, .union 85 25), (36, .union 85 29), (35, .union 86 15), (63, .union 89 30), (36, .union 90 23),
  (34, .union 131 23), (34, .union 131 25), (111, .union 131 28), (3, .union 140 25), (73, .union 140 26),
  (27, .union 140 76), (76, .union 148 25), (27, .union 148 84), (27, .union 152 88), (25, .union 153 23),
  (96, .union 193 13), (23, .union 193 21), (12, .union 193 28), (44, .union 194 26), (18, .union 194 84),
  (6, .union 259 84), (1, .union 259 86), (76, .union 259 88), (53, .union 259 152), (38, .union 259 153),
  (2, .union 268 77), (48, .union 268 194), (31, .union 269 23), (4, .union 269 25), (51, .union 269 84),
  (1, .union 270 78), (63, .union 270 141), (91, .union 277 15), (29, .union 278 27), (35, .union 278 78),
  (77, .union 280 22), (48, .union 280 67), (4, .union 281 21), (41, .union 281 77), (9, .union 282 67),
  (28, .union 284 259), (76, .union 321 268), (77, .union 321 276), (26, .union 322 149), (67, .union 322 195),
  (39, .union 322 276), (41, .union 323 27), (8, .union 323 150), (5, .union 323 269), (46, .union 323 281),
  (1, .union 332 195), (1, .union 340 195), (1, .union 344 195), (77, .union 385 13), (76, .union 385 14),
  (77, .union 386 14), (55, .union 386 282), (36, .union 387 142), (28, .union 387 150), (36, .union 387 154),
  (1, .union 396 195), (1, .union 404 195), (1, .union 408 195), (55, .union 448 27), (5, .union 448 85),
  (22, .union 448 152), (37, .union 449 149), (9, .union 450 276), (92, .union 480 21), (34, .union 481 21),
  (1, .union 482 84), (201, .union 483 7), (201, .union 483 11), (201, .union 483 19), (152, .union 483 69),
  (131, .union 483 70), (99, .union 483 71), (152, .union 483 73), (131, .union 483 74), (99, .union 483 75),
  (152, .union 483 81), (131, .union 483 82), (99, .union 483 83), (152, .union 483 133), (131, .union 483 134),
  (99, .union 483 135), (152, .union 483 137), (131, .union 483 138), (99, .union 483 139), (152, .union 483 145),
  (131, .union 483 146), (99, .union 483 147), (82, .union 483 196), (36, .union 483 197), (9, .union 483 198),
  (82, .union 483 200), (36, .union 483 201), (9, .union 483 202), (82, .union 483 208), (36, .union 483 209),
  (9, .union 483 210), (174, .union 483 261), (153, .union 483 262), (127, .union 483 263), (174, .union 483 265),
  (153, .union 483 266), (127, .union 483 267), (174, .union 483 273), (153, .union 483 274), (127, .union 483 275),
  (104, .union 483 324), (64, .union 483 325), (37, .union 483 326), (104, .union 483 328), (64, .union 483 329),
  (37, .union 483 330), (104, .union 483 336), (64, .union 483 337), (37, .union 483 338), (104, .union 483 388),
  (64, .union 483 389), (37, .union 483 390), (104, .union 483 392), (64, .union 483 393), (37, .union 483 394),
  (104, .union 483 400), (64, .union 483 401), (37, .union 483 402), (900, .known 511), (696, .known 510),
  (645, .known 509), (577, .known 507), (577, .known 503), (577, .known 495), (800, .known 479),
  (504, .fixed 223 true), (1650, .fixed 487 false), (1650, .fixed 491 false), (1650, .fixed 499 false), (5955, .fixed 483 true)]

def nineOuterRepairCase137_3 : NineOuterCase nineOuterRepairShape137 where
  d := 223
  a := (some 483)
  proof := .leaf nineOuterRepairLP137_3 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 223 (some 483)) nineOuterRepairLP137_3 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_4 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (10, .score 4),
  (23, .score 6), (11, .score 7), (10, .score 8), (11, .union 30 15), (44, .union 67 26),
  (60, .union 69 11), (13, .union 74 13), (70, .union 76 21), (12, .union 76 26), (91, .union 81 7),
  (39, .union 82 14), (4, .union 82 25), (66, .union 84 25), (27, .union 88 14), (5, .union 88 27),
  (59, .union 88 30), (161, .union 131 95), (161, .union 133 95), (161, .union 134 95), (91, .union 135 95),
  (161, .union 137 95), (161, .union 138 95), (91, .union 139 95), (161, .union 140 95), (91, .union 141 95),
  (91, .union 142 95), (170, .union 145 95), (170, .union 146 95), (102, .union 147 95), (170, .union 148 95),
  (102, .union 149 95), (102, .union 150 95), (170, .union 152 95), (102, .union 153 95), (102, .union 154 95),
  (102, .union 156 95), (82, .union 193 95), (82, .union 194 95), (82, .union 196 95), (82, .union 200 95),
  (91, .union 208 95), (168, .union 259 95), (168, .union 261 95), (168, .union 262 95), (100, .union 263 95),
  (168, .union 265 95), (168, .union 266 95), (100, .union 267 95), (168, .union 268 95), (100, .union 269 95),
  (100, .union 270 95), (177, .union 273 95), (177, .union 274 95), (111, .union 275 95), (177, .union 276 95),
  (111, .union 277 95), (111, .union 278 95), (177, .union 280 95), (111, .union 281 95), (111, .union 282 95),
  (111, .union 284 95), (89, .union 321 95), (89, .union 322 95), (89, .union 324 95), (89, .union 328 95),
  (98, .union 336 95), (9, .union 337 95), (9, .union 338 95), (9, .union 340 95), (9, .union 344 95),
  (14, .union 385 7), (14, .union 385 11), (14, .union 385 13), (22, .union 385 69), (82, .union 385 73),
  (123, .union 386 13), (45, .union 386 29), (20, .union 387 28), (50, .union 387 29), (30, .union 387 30),
  (14, .union 388 14), (43, .union 388 26), (12, .union 388 67), (82, .union 388 70), (4, .union 388 74),
  (50, .union 389 15), (50, .union 389 28), (100, .union 390 25), (140, .union 392 19), (2, .union 392 23),
  (26, .union 392 67), (100, .union 393 28), (100, .union 394 21), (97, .union 396 27), (3, .union 396 30),
  (57, .union 400 7), (17, .union 400 11), (7, .union 400 29), (65, .union 400 74), (7, .union 400 82),
  (25, .union 400 84), (82, .union 401 14), (30, .union 401 15), (11, .union 402 13), (100, .union 402 23),
  (71, .union 404 11), (40, .union 404 82), (111, .union 408 22), (30, .union 448 19), (59, .union 448 22),
  (9, .union 464 385), (72, .union 480 26), (14, .union 480 385), (14, .union 480 388), (900, .known 511),
  (607, .known 510), (607, .known 509), (607, .known 507), (607, .known 503), (628, .known 495),
  (800, .known 479), (2499, .fixed 223 false), (2748, .fixed 351 false), (280, .fixed 415 false), (548, .fixed 463 true),
  (6639, .fixed 95 true)]

def nineOuterRepairCase137_4 : NineOuterCase nineOuterRepairShape137 where
  d := 463
  a := (some 95)
  proof := .leaf nineOuterRepairLP137_4 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 463 (some 95)) nineOuterRepairLP137_4 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP137_5 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (4, .score 3), (10, .score 4),
  (17, .score 6), (17, .score 7), (17, .score 8), (73, .union 67 21), (12, .union 81 22),
  (63, .union 131 21), (23, .union 131 22), (117, .union 133 70), (17, .union 134 69), (101, .union 134 82),
  (129, .union 145 84), (6, .union 148 81), (13, .union 194 22), (28, .union 196 146), (6, .union 196 193),
  (64, .union 208 19), (207, .union 215 11), (207, .union 215 13), (207, .union 215 14), (145, .union 215 15),
  (219, .union 215 25), (219, .union 215 26), (161, .union 215 27), (219, .union 215 28), (161, .union 215 29),
  (161, .union 215 30), (56, .union 215 31), (171, .union 215 73), (171, .union 215 74), (100, .union 215 75),
  (171, .union 215 76), (100, .union 215 77), (100, .union 215 78), (183, .union 215 88), (115, .union 215 89),
  (115, .union 215 90), (115, .union 215 92), (171, .union 215 137), (171, .union 215 138), (100, .union 215 139),
  (171, .union 215 140), (100, .union 215 141), (100, .union 215 142), (183, .union 215 152), (115, .union 215 153),
  (115, .union 215 154), (115, .union 215 156), (136, .union 215 200), (55, .union 215 201), (55, .union 215 202),
  (55, .union 215 204), (70, .union 216 215), (117, .union 259 215), (117, .union 261 215), (117, .union 262 215),
  (30, .union 263 215), (71, .union 265 22), (44, .union 265 67), (56, .union 265 81), (41, .union 266 69),
  (8, .union 266 86), (123, .union 266 148), (55, .union 267 81), (45, .union 267 147), (19, .union 268 7),
  (76, .union 268 193), (48, .union 268 196), (29, .union 268 208), (45, .union 269 85), (55, .union 269 146),
  (4, .union 270 23), (129, .union 273 215), (129, .union 274 215), (45, .union 275 215), (129, .union 276 215),
  (45, .union 277 215), (45, .union 278 215), (30, .union 280 71), (32, .union 280 131), (30, .union 280 135),
  (1, .union 280 146), (69, .union 280 194), (11, .union 281 149), (87, .union 282 23), (28, .union 282 82),
  (60, .union 284 69), (82, .union 321 215), (82, .union 322 215), (82, .union 324 215), (25, .union 328 7),
  (100, .union 328 19), (11, .union 328 146), (55, .union 329 270), (55, .union 330 281), (50, .union 332 281),
  (5, .union 332 284), (94, .union 336 215), (19, .union 344 83), (51, .union 344 284), (82, .union 385 215),
  (82, .union 386 215), (82, .union 388 215), (109, .union 392 7), (27, .union 392 83), (20, .union 393 21),
  (35, .union 393 149), (34, .union 394 146), (20, .union 394 280), (38, .union 396 86), (17, .union 396 150),
  (94, .union 400 215), (28, .union 408 150), (41, .union 408 270), (46, .union 448 215), (9, .union 456 21),
  (45, .union 480 22), (900, .known 511), (600, .known 510), (600, .known 509), (600, .known 507),
  (731, .known 503), (628, .known 495), (800, .known 479), (4566, .fixed 223 false), (548, .fixed 463 true),
  (990, .fixed 471 false), (6972, .fixed 215 true)]

def nineOuterRepairCase137_5 : NineOuterCase nineOuterRepairShape137 where
  d := 463
  a := (some 215)
  proof := .leaf nineOuterRepairLP137_5 (lpPass_from_nineFast nineOuterRepairShape137 (shapeKnown 9 nineOuterRepairShape137)
    (outerFixed nineOuterRepairShape137 463 (some 215)) nineOuterRepairLP137_5 nineOuterRepairMask137 nineOuterRepairMask137OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
