import CardinalityNineOuterRepair51Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP51_0 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 2), (11, .score 4), (11, .score 5), (11, .score 6),
  (11, .score 7), (11, .score 8), (3, .union 112 100), (17, .union 134 112), (3, .union 176 50),
  (38, .union 176 98), (8, .union 176 135), (3, .union 176 164), (62, .union 194 112), (36, .union 196 112),
  (3, .union 208 84), (86, .union 208 100), (18, .union 224 82), (18, .union 240 164), (20, .union 262 112),
  (71, .union 274 208), (23, .union 292 112), (68, .union 292 224), (23, .union 304 84), (18, .union 304 98),
  (33, .union 304 146), (89, .union 304 148), (72, .union 322 240), (91, .union 324 176), (8, .union 336 23),
  (56, .union 336 146), (74, .union 336 162), (41, .union 352 7), (86, .union 352 50), (20, .union 352 274),
  (15, .union 352 276), (75, .union 368 276), (75, .union 386 224), (16, .union 386 368), (18, .union 388 176),
  (41, .union 400 7), (8, .union 400 82), (12, .union 400 84), (11, .union 400 263), (91, .union 400 290),
  (17, .union 416 22), (30, .union 416 52), (64, .union 416 82), (27, .union 416 194), (24, .union 416 336),
  (8, .union 432 39), (13, .union 432 162), (53, .union 432 196), (18, .union 432 322), (8, .union 448 71),
  (51, .union 448 84), (33, .union 448 98), (2, .union 448 162), (69, .union 448 164), (17, .union 464 70),
  (1, .union 464 322), (73, .union 464 388), (15, .union 480 7), (17, .union 480 38), (59, .union 480 52),
  (900, .known 511), (800, .known 510), (800, .known 503), (533, .fixed 247 true)]

def nineOuterRepairCase51_0 : NineOuterCase nineOuterRepairShape51 where
  d := 247
  a := none
  proof := .leaf nineOuterRepairLP51_0 (lpPass_from_nineFast nineOuterRepairShape51 (shapeKnown 9 nineOuterRepairShape51)
    (outerFixed nineOuterRepairShape51 247 none) nineOuterRepairLP51_0 nineOuterRepairMask51 nineOuterRepairMask51OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP51_1 : ShapeLPCombo 9 := [
  (22, .score 1), (22, .score 2), (11, .score 4), (11, .score 5), (11, .score 6),
  (11, .score 7), (11, .score 8), (29, .union 112 7), (89, .union 176 98), (91, .union 224 84),
  (8, .union 240 39), (48, .union 240 162), (21, .union 240 196), (17, .union 262 112), (47, .union 274 112),
  (9, .union 290 112), (77, .union 290 208), (85, .union 292 208), (17, .union 304 38), (55, .union 304 82),
  (45, .union 304 146), (45, .union 304 196), (69, .union 322 224), (89, .union 336 164), (74, .union 336 194),
  (91, .union 352 52), (38, .union 352 162), (26, .union 352 274), (3, .union 352 290), (3, .union 352 324),
  (46, .union 368 146), (46, .union 368 276), (74, .union 386 176), (15, .union 386 240), (36, .union 388 112),
  (8, .union 400 71), (36, .union 400 82), (24, .union 400 112), (8, .union 400 135), (86, .union 400 324),
  (2, .union 416 70), (89, .union 416 100), (17, .union 416 134), (3, .union 416 162), (23, .union 416 196),
  (8, .union 416 263), (18, .union 416 274), (91, .union 432 148), (1, .union 432 292), (68, .union 448 7),
  (20, .union 448 22), (11, .union 448 23), (53, .union 448 50), (3, .union 448 194), (3, .union 448 292),
  (3, .union 448 388), (16, .union 464 70), (6, .union 464 194), (20, .union 464 322), (50, .union 464 388),
  (38, .union 480 50), (6, .union 480 194), (45, .union 480 276), (900, .known 511), (800, .known 510),
  (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase51_1 : NineOuterCase nineOuterRepairShape51 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP51_1 (lpPass_from_nineFast nineOuterRepairShape51 (shapeKnown 9 nineOuterRepairShape51)
    (outerFixed nineOuterRepairShape51 502 none) nineOuterRepairLP51_1 nineOuterRepairMask51 nineOuterRepairMask51OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP51_2 : ShapeLPCombo 9 := [
  (17, .score 1), (14, .score 2), (14, .score 4), (14, .score 5), (14, .score 6),
  (14, .score 7), (14, .score 8), (25, .union 50 38), (42, .union 52 7), (46, .union 70 52),
  (42, .union 71 38), (42, .union 84 7), (25, .union 84 22), (21, .union 98 52), (25, .union 100 22),
  (19, .union 100 82), (61, .union 112 7), (21, .union 135 84), (22, .union 146 38), (47, .union 146 112),
  (42, .union 148 135), (1, .union 162 70), (21, .union 162 84), (67, .union 162 148), (100, .union 164 23),
  (47, .union 194 39), (4, .union 194 71), (38, .union 194 135), (15, .union 208 98), (64, .union 224 50),
  (19, .union 224 71), (25, .union 224 98), (89, .union 262 176), (28, .union 263 98), (42, .union 263 134),
  (25, .union 274 82), (42, .union 276 7), (42, .union 276 70), (6, .union 276 134), (19, .union 276 176),
  (64, .union 290 100), (25, .union 290 274), (42, .union 292 134), (93, .union 304 208), (39, .union 322 22),
  (19, .union 324 146), (25, .union 324 322), (92, .union 352 196), (8, .union 386 71), (17, .union 386 196),
  (64, .union 386 336), (53, .union 388 39), (26, .union 388 71), (14, .union 388 274), (15, .union 388 304),
  (25, .union 400 274), (67, .union 400 292), (17, .union 400 352), (64, .union 416 324), (44, .union 416 336),
  (44, .union 448 82), (8, .union 448 164), (31, .union 448 263), (25, .union 448 322), (900, .known 511),
  (800, .known 510), (800, .known 503), (492, .fixed 506 true)]

def nineOuterRepairCase51_2 : NineOuterCase nineOuterRepairShape51 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP51_2 (lpPass_from_nineFast nineOuterRepairShape51 (shapeKnown 9 nineOuterRepairShape51)
    (outerFixed nineOuterRepairShape51 506 none) nineOuterRepairLP51_2 nineOuterRepairMask51 nineOuterRepairMask51OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
