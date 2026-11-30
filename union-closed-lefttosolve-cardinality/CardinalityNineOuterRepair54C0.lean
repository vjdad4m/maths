import CardinalityNineOuterRepair54Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP54_0 : ShapeLPCombo 9 := [
  (26, .score 1), (15, .score 3), (11, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (4, .score 8), (92, .union 56 11), (89, .union 131 104), (115, .union 152 112),
  (39, .union 168 26), (37, .union 168 88), (2, .union 168 99), (2, .union 168 139), (2, .union 176 35),
  (13, .union 194 176), (89, .union 200 35), (25, .union 208 35), (28, .union 224 50), (23, .union 224 56),
  (38, .union 224 82), (51, .union 259 88), (35, .union 275 208), (116, .union 280 67), (13, .union 280 138),
  (7, .union 280 168), (55, .union 290 280), (2, .union 291 168), (15, .union 296 19), (35, .union 296 51),
  (27, .union 296 259), (24, .union 304 11), (13, .union 304 162), (55, .union 304 208), (9, .union 304 266),
  (98, .union 312 275), (27, .union 322 88), (10, .union 322 176), (36, .union 322 304), (51, .union 328 259),
  (44, .union 328 274), (54, .union 328 304), (35, .union 336 27), (10, .union 336 50), (13, .union 336 74),
  (13, .union 336 98), (35, .union 336 147), (13, .union 336 267), (34, .union 336 290), (8, .union 344 131),
  (90, .union 344 176), (71, .union 352 274), (2, .union 360 75), (63, .union 360 323), (98, .union 368 291),
  (9, .union 386 296), (38, .union 392 336), (95, .union 392 352), (33, .union 392 386), (13, .union 400 42),
  (12, .union 400 259), (88, .union 400 267), (47, .union 400 296), (16, .union 400 322), (16, .union 400 328),
  (85, .union 408 387), (52, .union 416 259), (80, .union 416 266), (33, .union 416 386), (19, .union 432 131),
  (14, .union 432 386), (127, .union 448 19), (38, .union 448 146), (65, .union 456 432), (33, .union 464 296),
  (65, .union 464 424), (37, .union 480 323), (15, .union 480 387), (13, .union 480 408), (900, .known 511),
  (800, .known 510), (800, .known 507), (641, .fixed 251 true)]

def nineOuterRepairCase54_0 : NineOuterCase nineOuterRepairShape54 where
  d := 251
  a := none
  proof := .leaf nineOuterRepairLP54_0 (lpPass_from_nineFast nineOuterRepairShape54 (shapeKnown 9 nineOuterRepairShape54)
    (outerFixed nineOuterRepairShape54 251 none) nineOuterRepairLP54_0 nineOuterRepairMask54 nineOuterRepairMask54OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP54_1 : ShapeLPCombo 9 := [
  (26, .score 1), (12, .score 3), (10, .score 4), (12, .score 5), (15, .score 6),
  (15, .score 7), (11, .score 8), (51, .union 56 11), (33, .union 88 26), (84, .union 88 35),
  (22, .union 88 75), (31, .union 104 11), (14, .union 112 26), (55, .union 120 51), (5, .union 120 75),
  (44, .union 152 50), (99, .union 152 104), (99, .union 168 131), (18, .union 176 51), (36, .union 176 138),
  (4, .union 200 11), (1, .union 208 27), (42, .union 208 82), (11, .union 208 194), (6, .union 216 74),
  (14, .union 216 83), (12, .union 216 147), (19, .union 224 131), (33, .union 240 98), (88, .union 259 112),
  (56, .union 259 176), (19, .union 274 176), (56, .union 280 35), (58, .union 280 42), (15, .union 280 176),
  (40, .union 280 224), (64, .union 290 208), (15, .union 291 168), (36, .union 296 184), (69, .union 296 200),
  (86, .union 304 67), (46, .union 304 146), (71, .union 312 27), (14, .union 312 83), (38, .union 322 112),
  (40, .union 328 11), (9, .union 328 19), (33, .union 328 163), (50, .union 336 224), (57, .union 336 296),
  (32, .union 344 147), (35, .union 344 323), (37, .union 352 162), (36, .union 352 200), (63, .union 352 266),
  (26, .union 360 74), (29, .union 360 184), (20, .union 386 168), (21, .union 386 232), (1, .union 386 352),
  (24, .union 392 50), (29, .union 392 99), (38, .union 392 336), (48, .union 392 368), (13, .union 400 11),
  (28, .union 400 67), (53, .union 400 274), (54, .union 400 328), (32, .union 408 139), (39, .union 408 387),
  (140, .union 416 19), (40, .union 424 267), (20, .union 424 368), (20, .union 432 26), (53, .union 432 291),
  (114, .union 448 56), (27, .union 456 267), (39, .union 464 304), (12, .union 480 83), (16, .union 480 312),
  (1, .union 480 424), (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase54_1 : NineOuterCase nineOuterRepairShape54 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP54_1 (lpPass_from_nineFast nineOuterRepairShape54 (shapeKnown 9 nineOuterRepairShape54)
    (outerFixed nineOuterRepairShape54 506 none) nineOuterRepairLP54_1 nineOuterRepairMask54 nineOuterRepairMask54OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP54_2 : ShapeLPCombo 9 := [
  (26, .score 1), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (7, .score 7), (8, .score 8), (89, .union 112 35), (7, .union 131 104), (70, .union 162 152),
  (12, .union 168 74), (1, .union 168 75), (12, .union 200 50), (12, .union 200 82), (68, .union 200 176),
  (45, .union 208 168), (41, .union 216 195), (17, .union 224 131), (11, .union 224 152), (52, .union 224 163),
  (34, .union 232 195), (44, .union 259 152), (57, .union 266 168), (63, .union 280 19), (14, .union 280 224),
  (34, .union 291 184), (87, .union 296 88), (47, .union 296 138), (1, .union 304 99), (31, .union 304 168),
  (102, .union 304 259), (14, .union 312 291), (33, .union 322 200), (10, .union 323 312), (102, .union 328 11),
  (32, .union 328 146), (1, .union 336 27), (22, .union 336 138), (13, .union 336 146), (53, .union 336 176),
  (22, .union 336 200), (22, .union 336 322), (1, .union 344 83), (7, .union 344 184), (12, .union 352 42),
  (49, .union 352 131), (15, .union 352 259), (57, .union 352 280), (25, .union 360 146), (25, .union 368 323),
  (26, .union 386 176), (89, .union 386 208), (12, .union 392 26), (11, .union 392 131), (12, .union 392 208),
  (53, .union 392 224), (46, .union 392 275), (57, .union 392 290), (27, .union 400 35), (82, .union 400 104),
  (11, .union 400 131), (69, .union 400 194), (3, .union 400 322), (14, .union 408 11), (59, .union 408 267),
  (53, .union 416 19), (1, .union 416 43), (105, .union 416 67), (22, .union 416 152), (11, .union 416 291),
  (75, .union 424 139), (23, .union 424 163), (1, .union 432 51), (78, .union 432 131), (6, .union 432 232),
  (13, .union 432 275), (89, .union 448 56), (11, .union 448 67), (75, .union 448 147), (16, .union 448 344),
  (1, .union 456 194), (41, .union 456 240), (57, .union 456 274), (2, .union 464 88), (97, .union 464 387),
  (12, .union 480 98), (24, .union 480 323), (37, .union 480 387), (26, .union 480 408), (900, .known 511),
  (800, .known 510), (800, .known 507), (313, .fixed 508 true), (406, .fixed 123 true)]

def nineOuterRepairCase54_2 : NineOuterCase nineOuterRepairShape54 where
  d := 508
  a := (some 123)
  proof := .leaf nineOuterRepairLP54_2 (lpPass_from_nineFast nineOuterRepairShape54 (shapeKnown 9 nineOuterRepairShape54)
    (outerFixed nineOuterRepairShape54 508 (some 123)) nineOuterRepairLP54_2 nineOuterRepairMask54 nineOuterRepairMask54OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP54_3 : ShapeLPCombo 9 := [
  (26, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (14, .score 6),
  (14, .score 7), (5, .score 8), (89, .union 56 11), (20, .union 67 56), (17, .union 112 51),
  (14, .union 112 67), (6, .union 152 75), (96, .union 152 104), (24, .union 168 146), (6, .union 195 152),
  (11, .union 200 195), (67, .union 208 168), (15, .union 224 98), (46, .union 259 112), (16, .union 259 168),
  (46, .union 266 176), (63, .union 274 176), (38, .union 280 200), (93, .union 280 224), (42, .union 280 275),
  (17, .union 296 131), (17, .union 304 163), (16, .union 304 208), (25, .union 304 290), (23, .union 312 67),
  (60, .union 312 267), (89, .union 322 296), (12, .union 323 104), (20, .union 328 19), (24, .union 328 162),
  (25, .union 328 208), (40, .union 328 259), (63, .union 328 304), (122, .union 336 35), (9, .union 336 98),
  (42, .union 336 259), (24, .union 344 74), (58, .union 344 275), (17, .union 352 43), (24, .union 352 194),
  (59, .union 352 200), (25, .union 352 290), (2, .union 360 50), (17, .union 360 99), (22, .union 360 131),
  (11, .union 360 323), (12, .union 368 75), (71, .union 368 323), (64, .union 386 296), (13, .union 392 26),
  (24, .union 392 82), (31, .union 392 112), (42, .union 392 131), (52, .union 392 304), (12, .union 400 26),
  (42, .union 400 131), (24, .union 400 138), (17, .union 400 139), (6, .union 400 323), (47, .union 400 352),
  (25, .union 400 386), (17, .union 408 27), (31, .union 408 360), (34, .union 408 387), (24, .union 416 42),
  (23, .union 416 50), (108, .union 416 88), (17, .union 416 147), (66, .union 424 67), (17, .union 424 291),
  (33, .union 432 11), (39, .union 432 290), (11, .union 432 392), (101, .union 448 19), (42, .union 448 259),
  (26, .union 448 274), (3, .union 448 296), (43, .union 456 266), (40, .union 456 267), (17, .union 464 83),
  (66, .union 464 387), (83, .union 480 291), (900, .known 511), (800, .known 510), (800, .known 507),
  (312, .fixed 508 true), (539, .fixed 250 true)]

def nineOuterRepairCase54_3 : NineOuterCase nineOuterRepairShape54 where
  d := 508
  a := (some 250)
  proof := .leaf nineOuterRepairLP54_3 (lpPass_from_nineFast nineOuterRepairShape54 (shapeKnown 9 nineOuterRepairShape54)
    (outerFixed nineOuterRepairShape54 508 (some 250)) nineOuterRepairLP54_3 nineOuterRepairMask54 nineOuterRepairMask54OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
