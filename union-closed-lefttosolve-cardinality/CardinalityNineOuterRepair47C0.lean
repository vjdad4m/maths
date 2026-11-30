import CardinalityNineOuterRepair47Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP47_0 : ShapeLPCombo 9 := [
  (15, .score 1), (15, .score 2), (15, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (11, .score 8), (33, .union 70 14), (30, .union 104 38), (56, .union 138 44),
  (56, .union 162 74), (33, .union 162 138), (33, .union 168 164), (56, .union 194 76), (33, .union 194 134),
  (33, .union 196 140), (33, .union 196 168), (7, .union 200 100), (7, .union 224 164), (33, .union 262 44),
  (22, .union 262 74), (59, .union 262 104), (11, .union 266 15), (30, .union 266 76), (74, .union 266 98),
  (59, .union 268 38), (56, .union 268 70), (22, .union 290 168), (81, .union 290 200), (89, .union 292 15),
  (4, .union 292 76), (22, .union 292 196), (22, .union 322 14), (89, .union 322 42), (15, .union 324 98),
  (11, .union 324 290), (11, .union 352 74), (56, .union 352 140), (48, .union 352 164), (22, .union 386 224),
  (11, .union 386 324), (81, .union 386 328), (81, .union 388 100), (33, .union 388 328), (59, .union 392 224),
  (56, .union 392 324), (33, .union 416 14), (56, .union 416 134), (4, .union 416 322), (22, .union 416 324),
  (115, .union 448 296), (900, .known 511), (800, .known 510), (800, .known 495), (533, .fixed 239 true)]

def nineOuterRepairCase47_0 : NineOuterCase nineOuterRepairShape47 where
  d := 239
  a := none
  proof := .leaf nineOuterRepairLP47_0 (lpPass_from_nineFast nineOuterRepairShape47 (shapeKnown 9 nineOuterRepairShape47)
    (outerFixed nineOuterRepairShape47 239 none) nineOuterRepairLP47_0 nineOuterRepairMask47 nineOuterRepairMask47OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP47_1 : ShapeLPCombo 9 := [
  (15, .score 1), (15, .score 2), (15, .score 3), (14, .score 5), (12, .score 6),
  (15, .score 7), (15, .score 8), (25, .union 70 15), (7, .union 70 38), (6, .union 76 42),
  (7, .union 76 44), (12, .union 76 74), (89, .union 98 14), (89, .union 134 104), (26, .union 140 44),
  (19, .union 162 138), (98, .union 168 100), (1, .union 194 44), (3, .union 200 44), (4, .union 200 194),
  (26, .union 224 15), (72, .union 224 70), (7, .union 224 196), (55, .union 262 44), (34, .union 262 194),
  (49, .union 266 15), (26, .union 266 38), (24, .union 268 98), (24, .union 268 104), (31, .union 268 140),
  (1, .union 268 162), (9, .union 268 224), (79, .union 290 196), (19, .union 290 266), (26, .union 292 38),
  (26, .union 292 164), (18, .union 292 196), (98, .union 296 74), (30, .union 322 164), (21, .union 322 292),
  (77, .union 324 162), (12, .union 324 322), (73, .union 328 42), (36, .union 328 164), (6, .union 352 100),
  (75, .union 352 138), (31, .union 352 140), (33, .union 386 38), (3, .union 386 324), (47, .union 388 322),
  (12, .union 388 324), (30, .union 388 386), (71, .union 392 194), (24, .union 392 386), (98, .union 416 200),
  (18, .union 448 42), (79, .union 448 76), (3, .union 448 100), (4, .union 448 200), (4, .union 448 386),
  (900, .known 511), (800, .known 510), (800, .known 495), (700, .fixed 494 true)]

def nineOuterRepairCase47_1 : NineOuterCase nineOuterRepairShape47 where
  d := 494
  a := none
  proof := .leaf nineOuterRepairLP47_1 (lpPass_from_nineFast nineOuterRepairShape47 (shapeKnown 9 nineOuterRepairShape47)
    (outerFixed nineOuterRepairShape47 494 none) nineOuterRepairLP47_1 nineOuterRepairMask47 nineOuterRepairMask47OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP47_2 : ShapeLPCombo 9 := [
  (15, .score 1), (15, .score 2), (11, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (89, .union 98 76), (1, .union 100 15), (4, .union 100 70),
  (26, .union 104 14), (11, .union 138 15), (26, .union 138 76), (85, .union 164 70), (30, .union 168 134),
  (89, .union 194 38), (89, .union 196 44), (89, .union 200 14), (26, .union 200 42), (33, .union 224 100),
  (53, .union 262 74), (24, .union 266 140), (89, .union 266 162), (2, .union 266 224), (78, .union 268 138),
  (37, .union 268 224), (4, .union 290 164), (85, .union 290 168), (32, .union 292 15), (23, .union 292 100),
  (4, .union 292 104), (36, .union 296 262), (28, .union 322 100), (61, .union 322 140), (79, .union 324 296),
  (26, .union 328 44), (62, .union 352 74), (17, .union 352 224), (10, .union 352 324), (89, .union 386 15),
  (89, .union 388 42), (85, .union 392 104), (30, .union 392 292), (89, .union 416 328), (59, .union 448 134),
  (30, .union 448 140), (900, .known 511), (800, .known 510), (800, .known 495), (533, .fixed 502 true)]

def nineOuterRepairCase47_2 : NineOuterCase nineOuterRepairShape47 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP47_2 (lpPass_from_nineFast nineOuterRepairShape47 (shapeKnown 9 nineOuterRepairShape47)
    (outerFixed nineOuterRepairShape47 502 none) nineOuterRepairLP47_2 nineOuterRepairMask47 nineOuterRepairMask47OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
