import CardinalityNineOuterRepair140Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP140_6 : ShapeLPCombo 9 := [
  (125, .score 0), (125, .score 1), (125, .score 2), (94, .score 3), (101, .score 4),
  (70, .score 5), (181, .score 7), (180, .score 8), (263, .union 19 13), (148, .union 35 30),
  (24, .union 41 23), (1000, .union 43 29), (136, .union 58 39), (604, .union 131 21), (381, .union 131 25),
  (290, .union 133 19), (695, .union 133 25), (597, .union 134 26), (388, .union 134 49), (359, .union 137 37),
  (845, .union 137 38), (99, .union 138 23), (498, .union 138 27), (281, .union 138 28), (326, .union 138 49),
  (79, .union 139 7), (202, .union 139 41), (8, .union 140 11), (458, .union 140 49), (707, .union 140 50),
  (30, .union 140 51), (171, .union 141 39), (110, .union 141 44), (281, .union 142 49), (616, .union 145 52),
  (537, .union 145 58), (271, .union 146 13), (328, .union 146 21), (554, .union 146 37), (183, .union 148 13),
  (457, .union 148 41), (496, .union 148 42), (16, .union 148 43), (827, .union 152 7), (272, .union 152 49),
  (272, .union 152 52), (511, .union 161 22), (333, .union 161 42), (67, .union 161 45), (87, .union 161 50),
  (30, .union 161 51), (344, .union 161 61), (499, .union 162 19), (535, .union 162 44), (337, .union 162 60),
  (87, .union 163 30), (81, .union 163 47), (328, .union 163 58), (493, .union 164 19), (879, .union 164 35),
  (496, .union 165 54), (496, .union 166 58), (472, .union 168 7), (272, .union 168 26), (502, .union 168 27),
  (344, .union 168 59), (777, .union 169 60), (777, .union 170 15), (991, .union 261 176), (991, .union 262 57),
  (8, .union 263 45), (525, .union 265 44), (105, .union 265 46), (88, .union 265 50), (492, .union 265 54),
  (139, .union 266 13), (8, .union 266 15), (612, .union 266 21), (359, .union 266 53), (91, .union 266 176),
  (289, .union 267 45), (523, .union 268 22), (687, .union 268 25), (185, .union 269 14), (104, .union 269 28),
  (289, .union 270 45), (510, .union 273 22), (606, .union 273 37), (42, .union 273 44), (244, .union 274 37),
  (166, .union 274 52), (293, .union 274 57), (456, .union 274 176), (223, .union 275 26), (456, .union 276 41),
  (702, .union 276 259), (78, .union 277 13), (145, .union 277 45), (223, .union 278 14), (634, .union 280 35),
  (359, .union 280 46), (385, .union 280 172), (136, .union 281 30), (344, .union 281 62), (24, .union 281 177),
  (123, .union 284 26), (381, .union 284 153), (595, .union 289 23), (693, .union 289 39), (89, .union 289 153),
  (1377, .union 290 28), (504, .union 291 56), (525, .union 292 42), (265, .union 292 43), (212, .union 292 57),
  (231, .union 292 60), (144, .union 292 172), (504, .union 293 51), (102, .union 294 35), (402, .union 294 45),
  (525, .union 296 11), (856, .union 296 53), (215, .union 296 149), (263, .union 297 56), (522, .union 297 184),
  (289, .union 298 30), (496, .union 298 154), (496, .union 300 156), (289, .union 300 259), (606, .union 304 51),
  (227, .union 304 54), (711, .union 304 180), (314, .union 305 13), (405, .union 305 46), (213, .union 306 38),
  (506, .union 306 41), (32, .union 308 56), (687, .union 308 177), (263, .union 312 26), (26, .union 312 153),
  (711, .union 312 178), (600, .union 385 56), (600, .union 386 44), (600, .union 388 56), (348, .union 392 13),
  (470, .union 392 184), (767, .union 400 50), (649, .union 416 11), (336, .union 416 41), (281, .union 424 50),
  (170, .union 432 44), (45, .union 432 51), (1189, .union 448 14), (285, .union 448 26), (628, .union 449 42),
  (413, .union 450 46), (215, .union 450 147), (413, .union 452 11), (215, .union 452 150), (705, .union 456 38),
  (204, .union 456 49), (339, .union 464 30), (504, .union 464 282), (876, .union 480 52), (248, .union 480 172),
  (82, .union 488 45), (151, .union 488 60), (152, .union 496 56), (9000, .known 511), (5877, .known 510),
  (5877, .known 509), (5877, .known 507), (6408, .known 503), (6283, .known 495), (6814, .known 479),
  (8000, .known 447), (5953, .fixed 415 true), (2562, .fixed 455 true)]

def nineOuterRepairCase140_6 : NineOuterCase nineOuterRepairShape140 where
  d := 415
  a := (some 455)
  proof := .leaf nineOuterRepairLP140_6 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 415 (some 455)) nineOuterRepairLP140_6 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_7 : ShapeLPCombo 9 := [
  (124, .score 0), (118, .score 1), (101, .score 2), (101, .score 3), (101, .score 4),
  (101, .score 5), (180, .score 7), (174, .score 8), (81, .union 43 29), (408, .union 51 45),
  (915, .union 53 30), (501, .union 131 13), (374, .union 131 22), (170, .union 131 44), (492, .union 133 22),
  (674, .union 133 25), (435, .union 134 25), (614, .union 134 28), (73, .union 135 38), (218, .union 135 52),
  (803, .union 137 38), (365, .union 138 7), (28, .union 138 38), (813, .union 138 49), (31, .union 139 23),
  (261, .union 139 52), (271, .union 140 37), (299, .union 140 49), (758, .union 140 50), (404, .union 141 45),
  (44, .union 141 52), (498, .union 142 39), (189, .union 145 52), (855, .union 145 60), (267, .union 146 38),
  (939, .union 146 41), (427, .union 148 35), (261, .union 148 41), (640, .union 148 42), (203, .union 152 39),
  (511, .union 152 41), (614, .union 152 42), (503, .union 161 42), (485, .union 161 52), (164, .union 161 56),
  (866, .union 162 19), (339, .union 162 52), (291, .union 163 30), (175, .union 164 19), (422, .union 164 28),
  (731, .union 164 58), (4, .union 165 43), (207, .union 165 46), (238, .union 165 51), (299, .union 166 15),
  (8, .union 166 50), (192, .union 166 61), (742, .union 168 21), (586, .union 168 38), (448, .union 169 46),
  (158, .union 170 27), (340, .union 170 49), (253, .union 261 62), (15, .union 261 161), (286, .union 261 177),
  (655, .union 261 180), (142, .union 262 28), (548, .union 262 50), (557, .union 262 57), (71, .union 263 13),
  (274, .union 263 27), (67, .union 265 7), (721, .union 265 22), (421, .union 265 58), (839, .union 266 37),
  (252, .union 266 43), (345, .union 267 45), (42, .union 268 27), (1328, .union 268 176), (202, .union 269 21),
  (300, .union 269 172), (43, .union 270 51), (509, .union 270 60), (5, .union 273 39), (342, .union 273 52),
  (862, .union 273 54), (400, .union 274 44), (493, .union 274 56), (355, .union 274 172), (345, .union 275 54),
  (327, .union 276 11), (405, .union 276 26), (526, .union 276 27), (111, .union 276 184), (502, .union 277 259),
  (552, .union 278 46), (199, .union 280 15), (1169, .union 280 35), (1, .union 280 58), (407, .union 281 21),
  (95, .union 281 259), (261, .union 284 23), (448, .union 284 149), (609, .union 289 25), (600, .union 289 26),
  (506, .union 290 7), (71, .union 290 11), (368, .union 290 21), (345, .union 291 28), (591, .union 292 26),
  (356, .union 292 28), (266, .union 292 49), (156, .union 292 178), (502, .union 293 43), (294, .union 294 39),
  (258, .union 294 44), (471, .union 296 11), (290, .union 296 14), (609, .union 296 37), (502, .union 297 15),
  (8, .union 298 41), (544, .union 298 184), (368, .union 300 29), (162, .union 300 43), (179, .union 300 53),
  (868, .union 304 13), (311, .union 304 51), (54, .union 304 58), (136, .union 304 153), (160, .union 305 26),
  (342, .union 305 178), (62, .union 306 53), (489, .union 306 259), (709, .union 308 23), (709, .union 312 29),
  (657, .union 385 7), (261, .union 386 11), (278, .union 386 13), (157, .union 386 134), (648, .union 388 14),
  (170, .union 388 22), (661, .union 392 44), (157, .union 392 266), (443, .union 400 50), (246, .union 400 57),
  (123, .union 400 145), (6, .union 400 282), (818, .union 416 14), (1222, .union 448 56), (303, .union 448 290),
  (391, .union 449 44), (312, .union 449 153), (498, .union 450 150), (254, .union 450 154), (254, .union 452 11),
  (655, .union 452 156), (364, .union 456 137), (545, .union 456 282), (212, .union 464 11), (291, .union 464 147),
  (244, .union 464 154), (162, .union 464 177), (555, .union 480 19), (354, .union 480 57), (9000, .known 511),
  (5892, .known 510), (5986, .known 509), (6283, .known 507), (6283, .known 503), (6283, .known 495),
  (6283, .known 479), (8000, .known 447), (5485, .fixed 415 true), (2061, .fixed 483 true)]

def nineOuterRepairCase140_7 : NineOuterCase nineOuterRepairShape140 where
  d := 415
  a := (some 483)
  proof := .leaf nineOuterRepairLP140_7 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 415 (some 483)) nineOuterRepairLP140_7 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_8 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (10, .score 4),
  (10, .score 5), (20, .score 7), (9, .score 8), (57, .union 30 21), (57, .union 46 45),
  (36, .union 49 27), (30, .union 49 44), (1, .union 50 46), (36, .union 53 39), (35, .union 54 42),
  (6, .union 60 53), (84, .union 131 14), (84, .union 133 25), (32, .union 134 11), (52, .union 134 19),
  (52, .union 137 14), (32, .union 137 21), (84, .union 138 63), (84, .union 140 63), (97, .union 145 63),
  (97, .union 146 63), (97, .union 148 63), (97, .union 152 63), (97, .union 161 63), (97, .union 162 63),
  (97, .union 164 63), (97, .union 168 63), (162, .union 265 63), (162, .union 266 63), (83, .union 267 63),
  (162, .union 268 63), (83, .union 269 63), (83, .union 270 63), (175, .union 273 63), (175, .union 274 63),
  (100, .union 275 63), (175, .union 276 63), (100, .union 277 63), (100, .union 278 63), (175, .union 280 63),
  (72, .union 282 13), (11, .union 282 53), (17, .union 282 184), (64, .union 284 23), (12, .union 284 43),
  (25, .union 284 261), (3, .union 289 19), (61, .union 289 28), (18, .union 289 39), (93, .union 289 176),
  (69, .union 290 13), (38, .union 290 27), (25, .union 290 44), (17, .union 290 45), (3, .union 290 54),
  (17, .union 290 180), (6, .union 290 261), (35, .union 291 29), (65, .union 291 60), (50, .union 292 26),
  (36, .union 292 28), (3, .union 292 49), (68, .union 292 56), (18, .union 292 176), (22, .union 293 11),
  (5, .union 293 14), (56, .union 293 15), (17, .union 293 177), (71, .union 294 25), (22, .union 294 29),
  (7, .union 294 43), (7, .union 296 28), (168, .union 296 52), (63, .union 297 22), (12, .union 297 42),
  (25, .union 297 261), (66, .union 298 21), (12, .union 298 259), (22, .union 298 263), (22, .union 300 28),
  (78, .union 300 49), (141, .union 304 7), (3, .union 304 42), (16, .union 304 46), (20, .union 304 60),
  (9, .union 304 263), (17, .union 305 29), (101, .union 305 56), (22, .union 306 43), (64, .union 306 57),
  (17, .union 306 178), (13, .union 306 261), (10, .union 308 23), (17, .union 308 30), (91, .union 308 58),
  (48, .union 312 51), (18, .union 312 53), (51, .union 312 263), (97, .union 313 63), (317, .union 316 63),
  (104, .union 385 41), (104, .union 386 42), (9, .union 387 43), (104, .union 388 26), (9, .union 389 41),
  (9, .union 390 54), (3, .union 392 19), (91, .union 392 22), (10, .union 392 37), (9, .union 393 50),
  (9, .union 394 51), (9, .union 396 262), (57, .union 400 38), (61, .union 400 262), (26, .union 401 57),
  (26, .union 402 262), (26, .union 404 262), (26, .union 408 262), (86, .union 416 19), (32, .union 416 50),
  (26, .union 417 51), (7, .union 418 19), (20, .union 418 39), (26, .union 420 54), (23, .union 424 43),
  (3, .union 424 261), (44, .union 432 50), (87, .union 448 11), (7, .union 448 28), (55, .union 448 38),
  (41, .union 448 41), (113, .union 449 37), (7, .union 449 51), (78, .union 450 44), (24, .union 450 50),
  (18, .union 450 54), (31, .union 452 37), (22, .union 452 44), (67, .union 452 259), (82, .union 456 259),
  (38, .union 456 261), (37, .union 464 50), (1, .union 464 177), (100, .union 464 281), (21, .union 465 261),
  (21, .union 466 35), (21, .union 468 38), (21, .union 472 28), (4, .union 480 19), (133, .union 480 35),
  (21, .union 481 38), (21, .union 482 50), (21, .union 484 53), (21, .union 488 49), (31, .union 496 261),
  (12, .union 496 262), (900, .known 511), (590, .known 510), (590, .known 509), (590, .known 507),
  (590, .known 503), (623, .known 495), (623, .known 479), (800, .known 447), (388, .fixed 191 false),
  (2151, .fixed 319 false), (388, .fixed 463 true), (3307, .fixed 63 true)]

def nineOuterRepairCase140_8 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 63)
  proof := .leaf nineOuterRepairLP140_8 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 63)) nineOuterRepairLP140_8 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_9 : ShapeLPCombo 9 := [
  (114, .score 0), (114, .score 1), (114, .score 2), (114, .score 3), (104, .score 4),
  (101, .score 5), (215, .score 7), (126, .score 8), (139, .union 19 13), (91, .union 35 14),
  (750, .union 41 22), (20, .union 46 7), (3, .union 46 19), (3, .union 50 13), (290, .union 50 15),
  (139, .union 53 26), (88, .union 58 53), (295, .union 60 35), (449, .union 131 21), (127, .union 131 25),
  (216, .union 131 26), (114, .union 131 42), (508, .union 133 25), (308, .union 133 51), (475, .union 134 30),
  (432, .union 134 44), (907, .union 137 26), (907, .union 138 56), (657, .union 140 35), (316, .union 145 37),
  (662, .union 145 56), (326, .union 146 21), (247, .union 146 30), (404, .union 146 37), (475, .union 148 19),
  (503, .union 148 41), (528, .union 152 22), (449, .union 152 41), (995, .union 161 42), (790, .union 162 44),
  (205, .union 162 56), (114, .union 163 42), (465, .union 164 11), (43, .union 164 19), (286, .union 164 28),
  (114, .union 165 28), (114, .union 166 22), (884, .union 168 19), (180, .union 265 37), (956, .union 265 54),
  (389, .union 265 262), (177, .union 266 37), (948, .union 266 52), (200, .union 266 164), (795, .union 267 52),
  (70, .union 268 37), (1152, .union 268 49), (303, .union 268 50), (795, .union 269 50), (343, .union 270 49),
  (453, .union 270 57), (20, .union 273 14), (552, .union 273 38), (1024, .union 273 176), (1023, .union 274 45),
  (139, .union 274 58), (278, .union 274 261), (320, .union 275 42), (480, .union 275 44), (87, .union 275 266),
  (1148, .union 276 11), (278, .union 276 25), (10, .union 276 38), (160, .union 276 42), (886, .union 277 58),
  (178, .union 278 43), (524, .union 278 57), (73, .union 280 22), (322, .union 280 38), (806, .union 280 51),
  (205, .union 280 178), (191, .union 280 259), (185, .union 281 278), (886, .union 282 53), (543, .union 284 15),
  (205, .union 284 262), (139, .union 289 19), (423, .union 289 26), (580, .union 289 28), (157, .union 289 54),
  (91, .union 289 153), (91, .union 289 154), (91, .union 289 156), (42, .union 289 176), (1000, .union 290 29),
  (250, .union 290 43), (114, .union 290 172), (250, .union 290 261), (818, .union 291 60), (91, .union 291 150),
  (139, .union 292 49), (91, .union 292 133), (250, .union 292 140), (114, .union 292 169), (205, .union 292 177),
  (818, .union 293 27), (91, .union 293 149), (772, .union 294 25), (137, .union 294 57), (333, .union 296 23),
  (182, .union 296 27), (139, .union 296 49), (91, .union 296 147), (210, .union 296 263), (91, .union 297 22),
  (818, .union 297 38), (909, .union 298 21), (659, .union 300 35), (250, .union 300 262), (76, .union 304 15),
  (129, .union 304 22), (1023, .union 304 39), (114, .union 304 170), (205, .union 304 184), (139, .union 304 284),
  (1000, .union 305 46), (1000, .union 306 13), (595, .union 308 43), (82, .union 308 180), (3, .union 312 19),
  (667, .union 312 23), (123, .union 312 180), (114, .union 385 259), (591, .union 385 262), (114, .union 386 266),
  (705, .union 386 292), (705, .union 388 28), (114, .union 388 261), (705, .union 392 7), (114, .union 392 385),
  (889, .union 400 7), (472, .union 416 13), (278, .union 416 30), (157, .union 416 274), (91, .union 432 262),
  (1503, .union 448 14), (111, .union 448 168), (250, .union 449 259), (659, .union 449 296), (25, .union 450 37),
  (884, .union 450 261), (586, .union 452 263), (323, .union 452 308), (701, .union 456 281), (208, .union 456 312),
  (29, .union 464 52), (971, .union 464 259), (530, .union 480 37), (381, .union 480 50), (111, .union 480 292),
  (9000, .known 511), (6068, .known 510), (6068, .known 509), (6068, .known 507), (6068, .known 503),
  (6240, .known 495), (6283, .known 479), (8000, .known 447), (11755, .fixed 319 false), (3932, .fixed 463 true),
  (3045, .fixed 159 true)]

def nineOuterRepairCase140_9 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 159)
  proof := .leaf nineOuterRepairLP140_9 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 159)) nineOuterRepairLP140_9 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_10 : ShapeLPCombo 9 := [
  (113, .score 0), (113, .score 1), (113, .score 2), (107, .score 3), (107, .score 4),
  (107, .score 5), (224, .score 7), (118, .score 8), (63, .union 19 14), (714, .union 37 26),
  (63, .union 42 37), (261, .union 49 30), (63, .union 49 38), (423, .union 54 41), (156, .union 57 22),
  (595, .union 131 22), (264, .union 131 42), (775, .union 133 28), (84, .union 133 44), (755, .union 134 21),
  (104, .union 134 26), (899, .union 137 26), (899, .union 138 56), (899, .union 140 37), (899, .union 145 41),
  (128, .union 146 11), (258, .union 146 25), (109, .union 146 28), (300, .union 146 56), (511, .union 148 25),
  (388, .union 148 56), (834, .union 152 44), (899, .union 161 42), (123, .union 162 41), (672, .union 162 44),
  (104, .union 162 49), (899, .union 164 49), (303, .union 168 13), (613, .union 168 14), (23, .union 168 50),
  (127, .union 265 21), (13, .union 265 35), (1004, .union 265 52), (190, .union 265 262), (155, .union 266 53),
  (629, .union 266 54), (713, .union 267 52), (235, .union 267 60), (247, .union 268 19), (1131, .union 268 35),
  (258, .union 268 51), (379, .union 269 49), (447, .union 269 50), (430, .union 273 38), (973, .union 273 46),
  (52, .union 273 178), (182, .union 273 262), (1052, .union 274 45), (9, .union 274 261), (127, .union 274 265),
  (79, .union 275 46), (869, .union 275 60), (1457, .union 276 11), (179, .union 276 43), (291, .union 277 38),
  (491, .union 277 42), (103, .union 277 56), (948, .union 278 57), (206, .union 280 35), (1000, .union 280 39),
  (897, .union 282 53), (103, .union 282 146), (873, .union 284 43), (127, .union 284 262), (791, .union 289 30),
  (486, .union 289 58), (52, .union 289 154), (52, .union 289 169), (190, .union 289 262), (573, .union 290 13),
  (127, .union 290 44), (937, .union 290 281), (833, .union 291 28), (115, .union 291 29), (481, .union 292 19),
  (1052, .union 292 27), (52, .union 292 153), (52, .union 292 177), (278, .union 293 50), (618, .union 293 58),
  (52, .union 293 180), (948, .union 294 25), (81, .union 296 23), (114, .union 296 35), (52, .union 296 156),
  (52, .union 296 170), (939, .union 296 176), (127, .union 296 261), (63, .union 296 281), (81, .union 297 22),
  (919, .union 297 23), (937, .union 298 29), (63, .union 298 277), (143, .union 300 21), (794, .union 300 51),
  (63, .union 300 56), (672, .union 304 15), (127, .union 304 19), (127, .union 304 21), (105, .union 304 152),
  (52, .union 304 172), (104, .union 304 184), (127, .union 304 262), (172, .union 304 263), (63, .union 304 266),
  (52, .union 305 38), (948, .union 305 270), (550, .union 306 13), (328, .union 306 15), (122, .union 306 269),
  (1000, .union 308 14), (328, .union 312 7), (724, .union 312 263), (587, .union 385 7), (104, .union 385 259),
  (127, .union 385 304), (818, .union 386 50), (345, .union 388 259), (104, .union 388 261), (104, .union 388 262),
  (266, .union 388 266), (584, .union 392 22), (274, .union 392 274), (722, .union 400 7), (137, .union 400 296),
  (859, .union 416 261), (91, .union 448 11), (251, .union 448 13), (840, .union 448 38), (11, .union 448 49),
  (238, .union 448 259), (175, .union 448 265), (212, .union 449 35), (273, .union 449 41), (359, .union 449 280),
  (65, .union 449 289), (759, .union 450 19), (150, .union 450 50), (909, .union 452 259), (525, .union 456 21),
  (261, .union 456 22), (175, .union 456 266), (675, .union 464 262), (175, .union 464 274), (111, .union 464 280),
  (3, .union 480 56), (498, .union 480 261), (349, .union 480 266), (111, .union 480 296), (9000, .known 511),
  (6087, .known 510), (6087, .known 509), (6087, .known 507), (6185, .known 503), (6185, .known 495),
  (6185, .known 479), (8000, .known 447), (16426, .fixed 319 false), (3797, .fixed 463 true), (3074, .fixed 183 true)]

def nineOuterRepairCase140_10 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 183)
  proof := .leaf nineOuterRepairLP140_10 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 183)) nineOuterRepairLP140_10 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_11 : ShapeLPCombo 9 := [
  (118, .score 0), (118, .score 1), (118, .score 2), (104, .score 3), (104, .score 4),
  (87, .score 5), (201, .score 7), (149, .score 8), (188, .union 29 27), (614, .union 37 26),
  (279, .union 53 27), (552, .union 54 45), (319, .union 131 13), (186, .union 131 41), (433, .union 131 51),
  (938, .union 133 11), (870, .union 134 19), (68, .union 134 28), (284, .union 137 19), (752, .union 137 21),
  (762, .union 138 56), (273, .union 138 60), (352, .union 140 21), (684, .union 140 57), (158, .union 145 22),
  (395, .union 145 37), (483, .union 145 50), (1035, .union 146 28), (229, .union 148 23), (806, .union 148 41),
  (371, .union 152 35), (762, .union 152 44), (372, .union 161 26), (783, .union 161 44), (915, .union 162 22),
  (239, .union 162 43), (279, .union 163 45), (758, .union 164 25), (397, .union 164 26), (63, .union 165 29),
  (216, .union 165 60), (237, .union 166 30), (28, .union 166 39), (14, .union 166 44), (389, .union 168 25),
  (490, .union 168 35), (373, .union 168 49), (153, .union 263 59), (90, .union 265 26), (711, .union 265 30),
  (224, .union 265 37), (339, .union 265 178), (36, .union 265 262), (529, .union 266 22), (337, .union 266 49),
  (130, .union 266 50), (405, .union 266 169), (223, .union 267 52), (219, .union 267 56), (153, .union 267 61),
  (533, .union 268 27), (222, .union 268 35), (646, .union 268 259), (595, .union 269 50), (595, .union 270 57),
  (1247, .union 273 38), (153, .union 273 62), (58, .union 274 42), (323, .union 274 45), (1020, .union 274 176),
  (573, .union 275 7), (22, .union 275 26), (222, .union 276 13), (109, .union 276 23), (264, .union 276 25),
  (401, .union 276 58), (405, .union 276 177), (573, .union 277 43), (22, .union 277 51), (595, .union 278 41),
  (534, .union 280 7), (417, .union 280 11), (505, .union 280 37), (43, .union 280 261), (251, .union 282 153),
  (65, .union 282 178), (405, .union 282 180), (473, .union 284 15), (248, .union 284 41), (402, .union 289 15),
  (188, .union 289 25), (52, .union 289 30), (117, .union 289 44), (279, .union 289 46), (341, .union 289 52),
  (141, .union 289 156), (218, .union 290 28), (341, .union 290 43), (341, .union 290 49), (125, .union 290 149),
  (495, .union 290 261), (749, .union 291 60), (347, .union 292 19), (221, .union 292 26), (341, .union 292 50),
  (125, .union 292 139), (125, .union 292 142), (125, .union 292 147), (125, .union 292 150), (110, .union 292 156),
  (606, .union 293 42), (18, .union 293 56), (125, .union 293 141), (749, .union 294 29), (341, .union 296 14),
  (699, .union 296 51), (29, .union 296 52), (232, .union 296 176), (317, .union 296 263), (387, .union 297 172),
  (488, .union 297 184), (875, .union 298 53), (536, .union 300 23), (134, .union 300 54), (205, .union 300 259),
  (382, .union 304 7), (1077, .union 304 13), (158, .union 304 44), (875, .union 305 46), (31, .union 306 7),
  (251, .union 306 154), (593, .union 306 281), (875, .union 308 58), (1000, .union 312 39), (303, .union 385 38),
  (418, .union 385 54), (264, .union 386 11), (339, .union 386 14), (118, .union 386 19), (16, .union 388 22),
  (655, .union 388 35), (50, .union 388 54), (515, .union 392 21), (116, .union 392 25), (187, .union 392 38),
  (4, .union 400 58), (815, .union 400 262), (938, .union 416 14), (125, .union 424 50), (125, .union 432 281),
  (1095, .union 448 42), (452, .union 448 259), (784, .union 449 49), (18, .union 450 172), (766, .union 450 261),
  (331, .union 452 52), (452, .union 452 262), (868, .union 456 52), (41, .union 456 60), (394, .union 464 28),
  (161, .union 464 50), (352, .union 464 56), (3, .union 464 281), (77, .union 480 42), (582, .union 480 56),
  (405, .union 480 170), (42, .union 488 184), (42, .union 496 52), (9000, .known 511), (5993, .known 510),
  (5993, .known 509), (5993, .known 507), (6230, .known 503), (6230, .known 495), (6520, .known 479),
  (8000, .known 447), (4219, .fixed 319 false), (4132, .fixed 463 true), (3514, .fixed 407 true)]

def nineOuterRepairCase140_11 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 407)
  proof := .leaf nineOuterRepairLP140_11 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 407)) nineOuterRepairLP140_11 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
