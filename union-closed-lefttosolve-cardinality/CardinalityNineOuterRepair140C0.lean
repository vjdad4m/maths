import CardinalityNineOuterRepair140Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP140_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (22, .score 7), (11, .score 8), (11, .union 21 14), (11, .union 35 13),
  (4, .union 37 25), (39, .union 39 29), (61, .union 41 22), (7, .union 41 29), (11, .union 49 38),
  (67, .union 50 13), (11, .union 56 19), (11, .union 56 38), (89, .union 131 21), (89, .union 133 25),
  (44, .union 134 21), (44, .union 134 28), (44, .union 137 22), (44, .union 137 42), (89, .union 138 35),
  (44, .union 140 38), (44, .union 140 52), (30, .union 145 29), (59, .union 145 38), (76, .union 146 41),
  (89, .union 148 44), (57, .union 152 11), (15, .union 152 29), (89, .union 161 28), (4, .union 162 52),
  (78, .union 164 42), (144, .union 259 56), (11, .union 259 164), (19, .union 261 42), (100, .union 261 58),
  (11, .union 262 21), (133, .union 262 49), (100, .union 263 57), (11, .union 265 19), (7, .union 265 152),
  (59, .union 265 168), (11, .union 266 22), (15, .union 266 39), (19, .union 266 52), (100, .union 266 53),
  (100, .union 267 52), (67, .union 268 35), (89, .union 268 51), (11, .union 268 259), (11, .union 270 51),
  (11, .union 273 41), (100, .union 273 60), (100, .union 274 45), (9, .union 274 152), (78, .union 275 44),
  (26, .union 276 42), (100, .union 276 43), (30, .union 276 168), (11, .union 276 265), (52, .union 280 37),
  (9, .union 280 39), (65, .union 280 54), (100, .union 281 46), (100, .union 282 37), (11, .union 289 19),
  (22, .union 289 22), (22, .union 289 30), (89, .union 289 176), (11, .union 289 266), (11, .union 290 37),
  (100, .union 291 284), (11, .union 292 21), (15, .union 292 25), (11, .union 292 41), (85, .union 292 162),
  (59, .union 293 27), (41, .union 293 30), (59, .union 294 25), (41, .union 294 27), (67, .union 296 7),
  (100, .union 296 23), (28, .union 297 22), (37, .union 297 30), (35, .union 297 54), (100, .union 298 277),
  (31, .union 300 19), (11, .union 300 266), (57, .union 300 274), (22, .union 304 11), (87, .union 304 15),
  (11, .union 304 26), (11, .union 304 28), (13, .union 304 146), (11, .union 304 262), (11, .union 305 38),
  (89, .union 305 270), (100, .union 306 269), (87, .union 308 11), (13, .union 308 15), (100, .union 312 7),
  (89, .union 385 13), (89, .union 386 14), (44, .union 388 19), (44, .union 388 290), (44, .union 392 261),
  (44, .union 392 292), (89, .union 400 26), (4, .union 416 261), (44, .union 416 273), (41, .union 416 280),
  (67, .union 448 14), (57, .union 448 19), (9, .union 448 29), (11, .union 448 273), (11, .union 448 290),
  (11, .union 448 304), (22, .union 449 28), (30, .union 449 38), (37, .union 449 39), (11, .union 449 289),
  (100, .union 450 278), (67, .union 452 26), (22, .union 452 49), (11, .union 452 262), (100, .union 456 290),
  (78, .union 464 265), (22, .union 464 275), (100, .union 480 50), (900, .known 511), (611, .known 510),
  (611, .known 509), (611, .known 507), (611, .known 503), (611, .known 495), (611, .known 479),
  (800, .known 447), (533, .fixed 191 true), (1750, .fixed 319 false), (167, .fixed 287 true)]

def nineOuterRepairCase140_0 : NineOuterCase nineOuterRepairShape140 where
  d := 191
  a := (some 287)
  proof := .leaf nineOuterRepairLP140_0 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 191 (some 287)) nineOuterRepairLP140_0 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (22, .score 7), (11, .score 8), (11, .union 21 14), (4, .union 35 14),
  (11, .union 35 23), (11, .union 37 28), (56, .union 37 30), (7, .union 43 14), (4, .union 43 26),
  (89, .union 46 23), (7, .union 50 27), (22, .union 58 7), (11, .union 58 14), (22, .union 131 13),
  (44, .union 131 21), (89, .union 133 22), (15, .union 134 44), (74, .union 134 56), (89, .union 137 21),
  (67, .union 138 28), (22, .union 138 41), (67, .union 140 22), (22, .union 140 35), (89, .union 145 37),
  (41, .union 146 42), (48, .union 146 56), (44, .union 148 13), (44, .union 148 44), (19, .union 161 11),
  (11, .union 161 28), (48, .union 161 42), (44, .union 162 41), (44, .union 162 56), (89, .union 168 52),
  (11, .union 259 14), (56, .union 259 52), (89, .union 259 60), (163, .union 261 26), (111, .union 262 49),
  (56, .union 262 57), (44, .union 263 57), (26, .union 263 58), (11, .union 265 37), (89, .union 265 38),
  (56, .union 266 49), (11, .union 266 52), (100, .union 266 53), (100, .union 267 54), (100, .union 268 51),
  (41, .union 268 176), (4, .union 269 22), (7, .union 269 25), (41, .union 269 58), (11, .union 269 60),
  (7, .union 273 22), (4, .union 273 269), (11, .union 274 14), (107, .union 274 44), (11, .union 274 46),
  (11, .union 274 52), (4, .union 274 261), (100, .union 275 45), (11, .union 276 161), (89, .union 276 164),
  (44, .union 276 176), (89, .union 277 43), (100, .union 278 41), (19, .union 280 35), (100, .union 280 39),
  (4, .union 280 176), (78, .union 281 38), (11, .union 281 274), (100, .union 284 35), (11, .union 289 50),
  (11, .union 289 277), (13, .union 290 29), (89, .union 290 152), (11, .union 291 263), (33, .union 291 269),
  (156, .union 292 25), (11, .union 292 270), (100, .union 293 282), (4, .union 294 25), (93, .union 294 27),
  (4, .union 294 28), (44, .union 296 7), (67, .union 296 19), (11, .union 296 35), (22, .union 296 131),
  (11, .union 296 274), (11, .union 296 276), (30, .union 297 30), (22, .union 298 21), (78, .union 298 29),
  (100, .union 300 19), (26, .union 304 11), (100, .union 304 15), (33, .union 304 270), (11, .union 305 265),
  (100, .union 306 13), (100, .union 308 11), (100, .union 312 7), (48, .union 385 50), (33, .union 385 280),
  (7, .union 385 304), (22, .union 386 11), (67, .union 386 289), (74, .union 388 28), (15, .union 388 30),
  (89, .union 392 273), (78, .union 400 42), (56, .union 416 273), (33, .union 416 291), (111, .union 448 14),
  (11, .union 448 276), (11, .union 448 281), (11, .union 448 290), (22, .union 448 291), (11, .union 449 259),
  (19, .union 449 263), (70, .union 449 297), (44, .union 450 265), (56, .union 450 270), (100, .union 452 50),
  (11, .union 456 265), (11, .union 456 280), (78, .union 456 289), (9, .union 464 29), (26, .union 464 268),
  (11, .union 464 273), (54, .union 464 290), (89, .union 480 305), (11, .union 480 400), (900, .known 511),
  (611, .known 510), (611, .known 509), (611, .known 507), (611, .known 503), (611, .known 495),
  (611, .known 479), (800, .known 447), (533, .fixed 191 true), (1594, .fixed 319 false), (311, .fixed 399 true)]

def nineOuterRepairCase140_1 : NineOuterCase nineOuterRepairShape140 where
  d := 191
  a := (some 399)
  proof := .leaf nineOuterRepairLP140_1 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 191 (some 399)) nineOuterRepairLP140_1 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_2 : ShapeLPCombo 9 := [
  (113, .score 0), (113, .score 1), (113, .score 2), (107, .score 3), (107, .score 4),
  (107, .score 5), (224, .score 7), (118, .score 8), (63, .union 19 13), (352, .union 35 28),
  (63, .union 38 21), (254, .union 39 26), (63, .union 42 13), (948, .union 49 46), (124, .union 131 26),
  (734, .union 131 28), (859, .union 133 25), (632, .union 134 26), (52, .union 134 50), (132, .union 137 30),
  (767, .union 137 35), (545, .union 138 19), (354, .union 138 38), (616, .union 140 50), (283, .union 140 60),
  (899, .union 145 7), (616, .union 146 11), (283, .union 146 42), (75, .union 148 13), (352, .union 148 25),
  (681, .union 152 44), (258, .union 152 60), (536, .union 161 13), (311, .union 161 56), (899, .union 162 52),
  (749, .union 164 41), (828, .union 168 14), (52, .union 169 25), (52, .union 170 38), (52, .union 172 14),
  (939, .union 176 42), (52, .union 177 25), (52, .union 178 22), (104, .union 184 46), (190, .union 259 13),
  (52, .union 259 27), (1018, .union 259 54), (492, .union 261 56), (1104, .union 261 58), (402, .union 262 25),
  (1104, .union 262 57), (896, .union 263 56), (127, .union 265 44), (182, .union 265 60), (150, .union 265 164),
  (1052, .union 266 53), (59, .union 266 56), (10, .union 268 38), (980, .union 268 51), (472, .union 268 148),
  (907, .union 270 21), (25, .union 270 37), (16, .union 270 49), (127, .union 273 13), (190, .union 273 22),
  (63, .union 273 41), (127, .union 273 52), (353, .union 274 13), (1052, .union 274 45), (163, .union 275 52),
  (431, .union 276 42), (1052, .union 276 43), (34, .union 276 54), (904, .union 278 41), (76, .union 280 14),
  (292, .union 280 35), (1198, .union 280 38), (75, .union 281 19), (42, .union 281 22), (72, .union 281 51),
  (131, .union 281 52), (1000, .union 282 37), (51, .union 284 22), (357, .union 284 39), (523, .union 289 22),
  (920, .union 289 30), (52, .union 289 153), (52, .union 289 161), (90, .union 289 262), (1052, .union 290 29),
  (127, .union 290 49), (175, .union 290 134), (52, .union 290 154), (52, .union 290 180), (127, .union 290 265),
  (567, .union 291 28), (381, .union 291 60), (75, .union 292 7), (117, .union 292 14), (93, .union 292 50),
  (948, .union 292 267), (489, .union 293 15), (459, .union 293 26), (26, .union 294 259), (242, .union 294 265),
  (680, .union 294 281), (1000, .union 296 23), (63, .union 296 28), (5, .union 296 274), (608, .union 296 277),
  (956, .union 297 50), (44, .union 297 278), (706, .union 298 21), (294, .union 298 277), (1000, .union 300 27),
  (511, .union 304 15), (61, .union 305 11), (216, .union 305 13), (248, .union 305 26), (52, .union 305 156),
  (52, .union 306 13), (948, .union 306 269), (1000, .union 308 11), (663, .union 312 7), (389, .union 312 39),
  (818, .union 385 22), (376, .union 386 275), (443, .union 386 304), (43, .union 388 273), (52, .union 388 276),
  (723, .union 388 304), (859, .union 392 273), (526, .union 400 266), (52, .union 400 273), (52, .union 400 274),
  (229, .union 400 292), (397, .union 416 52), (409, .union 416 275), (52, .union 416 290), (604, .union 448 14),
  (542, .union 448 49), (175, .union 448 268), (175, .union 448 274), (111, .union 448 280), (265, .union 449 35),
  (175, .union 449 273), (46, .union 449 277), (423, .union 449 305), (909, .union 450 44), (143, .union 452 19),
  (592, .union 452 284), (175, .union 452 292), (651, .union 456 37), (310, .union 456 259), (85, .union 464 49),
  (809, .union 464 265), (67, .union 464 276), (850, .union 480 19), (111, .union 480 168), (9000, .known 511),
  (6087, .known 510), (6087, .known 509), (6087, .known 507), (6185, .known 503), (6185, .known 495),
  (6185, .known 479), (8000, .known 447), (5225, .fixed 191 true), (16538, .fixed 319 false), (1835, .fixed 455 true)]

def nineOuterRepairCase140_2 : NineOuterCase nineOuterRepairShape140 where
  d := 191
  a := (some 455)
  proof := .leaf nineOuterRepairLP140_2 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 191 (some 455)) nineOuterRepairLP140_2 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_3 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (12, .score 5), (21, .score 7), (10, .score 8), (35, .union 19 13), (21, .union 37 25),
  (35, .union 41 14), (3, .union 49 43), (14, .union 49 45), (35, .union 52 42), (35, .union 52 51),
  (32, .union 56 35), (92, .union 131 13), (43, .union 133 45), (49, .union 133 49), (92, .union 134 35),
  (47, .union 137 21), (45, .union 137 56), (92, .union 138 28), (46, .union 140 26), (46, .union 140 37),
  (92, .union 145 63), (92, .union 146 63), (92, .union 148 63), (92, .union 152 63), (92, .union 161 63),
  (92, .union 162 63), (92, .union 164 63), (92, .union 168 63), (170, .union 261 63), (170, .union 262 63),
  (100, .union 263 63), (170, .union 265 63), (170, .union 266 63), (100, .union 267 63), (170, .union 268 63),
  (100, .union 269 63), (100, .union 270 63), (170, .union 273 63), (170, .union 274 63), (100, .union 275 63),
  (170, .union 276 63), (100, .union 277 63), (100, .union 278 63), (170, .union 280 63), (100, .union 281 63),
  (16, .union 284 14), (16, .union 284 25), (18, .union 284 35), (50, .union 284 49), (84, .union 289 30),
  (16, .union 289 42), (15, .union 289 44), (16, .union 289 52), (39, .union 289 60), (13, .union 290 19),
  (11, .union 290 21), (95, .union 290 25), (16, .union 290 37), (26, .union 290 53), (8, .union 290 56),
  (42, .union 291 28), (58, .union 291 53), (16, .union 292 42), (16, .union 292 54), (46, .union 292 57),
  (92, .union 292 176), (17, .union 293 42), (32, .union 293 50), (51, .union 293 58), (38, .union 294 57),
  (62, .union 294 282), (84, .union 296 23), (16, .union 296 28), (1, .union 296 45), (16, .union 296 49),
  (8, .union 296 50), (45, .union 296 54), (39, .union 297 22), (61, .union 297 38), (100, .union 298 21),
  (81, .union 300 43), (19, .union 300 259), (83, .union 304 11), (84, .union 304 15), (3, .union 304 259),
  (50, .union 305 14), (50, .union 305 39), (57, .union 306 29), (21, .union 306 44), (22, .union 306 45),
  (16, .union 308 13), (84, .union 308 27), (22, .union 312 7), (27, .union 312 29), (51, .union 312 46),
  (87, .union 385 26), (17, .union 385 58), (25, .union 386 26), (79, .union 386 44), (11, .union 387 7),
  (5, .union 387 51), (11, .union 388 52), (93, .union 388 259), (16, .union 389 35), (16, .union 390 7),
  (15, .union 392 13), (29, .union 392 51), (60, .union 392 56), (16, .union 393 58), (4, .union 394 45),
  (12, .union 394 56), (16, .union 396 42), (104, .union 400 22), (16, .union 401 42), (16, .union 402 14),
  (15, .union 404 22), (1, .union 404 44), (16, .union 408 50), (78, .union 416 41), (26, .union 416 44),
  (16, .union 417 49), (16, .union 418 51), (16, .union 420 52), (16, .union 424 54), (16, .union 432 44),
  (109, .union 448 7), (76, .union 448 38), (75, .union 449 37), (45, .union 449 41), (4, .union 450 38),
  (34, .union 450 39), (43, .union 450 42), (38, .union 450 282), (8, .union 451 25), (34, .union 452 46),
  (45, .union 452 60), (41, .union 452 259), (8, .union 454 54), (33, .union 456 14), (86, .union 456 50),
  (8, .union 458 38), (8, .union 460 14), (109, .union 464 19), (10, .union 464 49), (8, .union 465 50),
  (8, .union 468 28), (8, .union 472 25), (75, .union 480 11), (45, .union 480 52), (1, .union 481 25),
  (7, .union 481 259), (8, .union 482 38), (8, .union 484 259), (8, .union 488 50), (8, .union 496 25),
  (900, .known 511), (604, .known 510), (604, .known 509), (604, .known 507), (604, .known 503),
  (604, .known 495), (604, .known 479), (800, .known 447), (183, .fixed 191 false), (2717, .fixed 319 false),
  (527, .fixed 415 true), (3263, .fixed 63 true)]

def nineOuterRepairCase140_3 : NineOuterCase nineOuterRepairShape140 where
  d := 415
  a := (some 63)
  proof := .leaf nineOuterRepairLP140_3 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 415 (some 63)) nineOuterRepairLP140_3 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_4 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (10, .score 5), (22, .score 7), (12, .score 8), (11, .union 19 13), (47, .union 44 19),
  (72, .union 52 43), (35, .union 58 7), (89, .union 131 28), (68, .union 133 11), (19, .union 133 26),
  (65, .union 134 13), (8, .union 134 37), (56, .union 137 28), (33, .union 137 44), (67, .union 138 22),
  (1, .union 138 27), (21, .union 138 41), (67, .union 140 26), (22, .union 140 42), (89, .union 146 21),
  (44, .union 148 7), (44, .union 148 11), (78, .union 152 21), (11, .union 152 35), (21, .union 161 25),
  (75, .union 161 56), (96, .union 162 37), (9, .union 163 7), (36, .union 164 41), (60, .union 164 42),
  (9, .union 166 37), (96, .union 168 35), (9, .union 169 37), (5, .union 170 35), (89, .union 261 145),
  (1, .union 261 176), (115, .union 262 41), (36, .union 262 57), (91, .union 263 56), (109, .union 265 54),
  (39, .union 266 37), (109, .union 266 53), (11, .union 266 58), (91, .union 267 52), (55, .union 268 49),
  (15, .union 268 51), (22, .union 268 259), (91, .union 269 50), (5, .union 270 49), (73, .union 270 57),
  (22, .union 273 13), (1, .union 273 42), (105, .union 273 45), (13, .union 274 25), (11, .union 274 49),
  (9, .union 274 165), (95, .union 274 176), (22, .union 274 268), (100, .union 276 15), (18, .union 276 27),
  (11, .union 276 49), (8, .union 276 56), (22, .union 276 259), (91, .union 277 42), (31, .union 278 13),
  (2, .union 278 41), (58, .union 278 49), (63, .union 280 38), (96, .union 280 39), (31, .union 281 7),
  (50, .union 281 46), (9, .union 281 259), (6, .union 284 35), (85, .union 284 51), (100, .union 289 30),
  (6, .union 289 60), (12, .union 289 270), (100, .union 290 29), (9, .union 290 37), (11, .union 290 44),
  (11, .union 290 52), (16, .union 290 134), (9, .union 290 177), (100, .union 291 60), (108, .union 292 19),
  (2, .union 292 35), (45, .union 292 58), (81, .union 293 26), (19, .union 293 58), (100, .union 294 25),
  (11, .union 296 11), (11, .union 296 13), (81, .union 296 27), (11, .union 296 49), (3, .union 296 60),
  (2, .union 296 133), (9, .union 296 172), (9, .union 296 178), (9, .union 296 180), (9, .union 296 184),
  (100, .union 297 22), (100, .union 298 23), (9, .union 300 51), (91, .union 300 275), (11, .union 304 11),
  (100, .union 305 14), (26, .union 306 13), (4, .union 306 45), (37, .union 308 43), (59, .union 308 46),
  (4, .union 308 170), (13, .union 312 39), (75, .union 312 259), (32, .union 385 11), (22, .union 385 49),
  (9, .union 385 261), (9, .union 385 265), (9, .union 385 273), (38, .union 386 50), (9, .union 386 274),
  (22, .union 386 282), (13, .union 386 312), (45, .union 388 50), (9, .union 388 259), (9, .union 388 262),
  (19, .union 388 265), (82, .union 392 44), (45, .union 400 268), (37, .union 400 289), (43, .union 416 14),
  (22, .union 416 28), (23, .union 416 35), (47, .union 448 7), (23, .union 448 14), (22, .union 448 265),
  (22, .union 448 273), (11, .union 448 289), (11, .union 448 290), (11, .union 448 292), (11, .union 448 296),
  (22, .union 449 259), (69, .union 449 282), (33, .union 450 25), (20, .union 450 38), (39, .union 450 261),
  (22, .union 452 261), (69, .union 452 304), (3, .union 456 37), (87, .union 456 304), (91, .union 464 38),
  (30, .union 480 35), (70, .union 480 306), (900, .known 511), (611, .known 510), (611, .known 509),
  (611, .known 507), (611, .known 503), (611, .known 495), (628, .known 479), (800, .known 447),
  (1564, .fixed 319 false), (548, .fixed 415 true), (298, .fixed 175 true)]

def nineOuterRepairCase140_4 : NineOuterCase nineOuterRepairShape140 where
  d := 415
  a := (some 175)
  proof := .leaf nineOuterRepairLP140_4 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 415 (some 175)) nineOuterRepairLP140_4 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_5 : ShapeLPCombo 9 := [
  (114, .score 0), (114, .score 1), (114, .score 2), (104, .score 3), (111, .score 4),
  (101, .score 5), (175, .score 7), (165, .score 8), (148, .union 30 13), (111, .union 35 21),
  (488, .union 38 25), (37, .union 42 37), (1091, .union 57 46), (674, .union 131 14), (500, .union 131 26),
  (227, .union 133 19), (697, .union 133 51), (696, .union 134 21), (151, .union 134 25), (326, .union 134 26),
  (70, .union 135 43), (265, .union 135 52), (701, .union 137 42), (486, .union 138 22), (254, .union 138 25),
  (504, .union 138 49), (426, .union 139 44), (175, .union 140 11), (689, .union 140 38), (380, .union 140 49),
  (394, .union 141 39), (426, .union 142 23), (533, .union 145 52), (664, .union 145 56), (59, .union 146 11),
  (656, .union 146 43), (632, .union 148 11), (566, .union 148 35), (812, .union 152 21), (456, .union 152 37),
  (26, .union 161 13), (281, .union 161 27), (850, .union 161 28), (59, .union 161 39), (52, .union 161 50),
  (723, .union 162 19), (544, .union 162 22), (83, .union 163 28), (374, .union 163 56), (56, .union 164 15),
  (457, .union 165 15), (457, .union 166 15), (675, .union 168 13), (664, .union 168 50), (548, .union 169 27),
  (548, .union 170 39), (1212, .union 261 164), (278, .union 262 26), (841, .union 262 41), (915, .union 265 52),
  (396, .union 265 178), (315, .union 266 30), (181, .union 266 35), (667, .union 266 49), (513, .union 267 38),
  (171, .union 268 27), (228, .union 268 41), (98, .union 268 53), (71, .union 268 60), (743, .union 268 259),
  (513, .union 269 172), (513, .union 270 54), (40, .union 273 13), (413, .union 273 54), (482, .union 273 146),
  (329, .union 273 177), (345, .union 274 25), (458, .union 274 56), (461, .union 274 184), (452, .union 275 30),
  (833, .union 276 35), (432, .union 276 37), (84, .union 277 30), (35, .union 277 42), (333, .union 277 51),
  (452, .union 278 25), (528, .union 280 41), (238, .union 280 259), (21, .union 281 44), (492, .union 281 45),
  (30, .union 281 57), (366, .union 284 150), (177, .union 284 154), (414, .union 289 42), (921, .union 289 176),
  (100, .union 290 26), (557, .union 290 28), (677, .union 290 37), (483, .union 291 23), (61, .union 291 53),
  (200, .union 292 28), (163, .union 292 41), (364, .union 292 50), (607, .union 292 58), (439, .union 293 26),
  (104, .union 293 54), (514, .union 294 58), (29, .union 294 261), (204, .union 296 13), (595, .union 296 14),
  (277, .union 296 153), (329, .union 296 263), (634, .union 297 50), (599, .union 298 45), (35, .union 298 172),
  (634, .union 300 53), (669, .union 304 19), (238, .union 304 53), (365, .union 304 137), (574, .union 305 42),
  (574, .union 306 13), (305, .union 308 22), (47, .union 308 26), (221, .union 308 44), (79, .union 312 29),
  (364, .union 312 43), (128, .union 312 133), (93, .union 312 263), (89, .union 385 37), (121, .union 385 133),
  (30, .union 385 137), (33, .union 385 141), (366, .union 385 149), (179, .union 385 153), (158, .union 386 177),
  (569, .union 386 280), (397, .union 388 14), (300, .union 388 60), (121, .union 388 262), (199, .union 392 7),
  (604, .union 392 44), (87, .union 392 304), (751, .union 400 60), (91, .union 400 386), (801, .union 416 11),
  (91, .union 424 178), (30, .union 432 44), (1397, .union 448 7), (148, .union 448 137), (74, .union 448 176),
  (909, .union 449 29), (279, .union 450 154), (259, .union 450 259), (111, .union 450 416), (163, .union 452 49),
  (487, .union 452 180), (259, .union 452 450), (12, .union 456 29), (297, .union 456 176), (148, .union 456 266),
  (543, .union 456 282), (366, .union 464 147), (457, .union 464 156), (117, .union 464 184), (284, .union 480 22),
  (458, .union 480 44), (288, .union 480 56), (9000, .known 511), (6054, .known 510), (6054, .known 509),
  (6054, .known 507), (6226, .known 503), (6111, .known 495), (6283, .known 479), (8000, .known 447),
  (5485, .fixed 415 true), (3199, .fixed 423 true)]

def nineOuterRepairCase140_5 : NineOuterCase nineOuterRepairShape140 where
  d := 415
  a := (some 423)
  proof := .leaf nineOuterRepairLP140_5 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 415 (some 423)) nineOuterRepairLP140_5 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
