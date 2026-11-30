import CardinalityNineOuterRepair52Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP52_0 : ShapeLPCombo 9 := [
  (7, .score 0), (7, .score 1), (11, .score 4), (18, .score 5), (18, .score 6),
  (18, .score 7), (18, .score 8), (66, .union 81 51), (27, .union 83 35), (30, .union 131 82),
  (52, .union 145 112), (8, .union 147 35), (52, .union 147 49), (33, .union 147 99), (89, .union 161 67),
  (34, .union 162 19), (14, .union 162 67), (41, .union 162 81), (55, .union 176 82), (68, .union 193 35),
  (63, .union 208 19), (12, .union 224 19), (33, .union 259 97), (12, .union 259 112), (89, .union 259 194),
  (33, .union 259 195), (60, .union 273 50), (72, .union 273 83), (8, .union 273 176), (89, .union 274 98),
  (52, .union 274 131), (19, .union 275 50), (56, .union 275 97), (3, .union 275 146), (21, .union 275 193),
  (14, .union 289 19), (5, .union 289 82), (70, .union 289 146), (85, .union 290 131), (4, .union 290 146),
  (33, .union 291 81), (63, .union 304 67), (21, .union 321 19), (61, .union 321 50), (7, .union 321 147),
  (89, .union 322 145), (63, .union 336 146), (12, .union 352 19), (89, .union 385 49), (39, .union 386 19),
  (50, .union 386 82), (33, .union 387 51), (63, .union 400 35), (12, .union 416 19), (12, .union 448 19),
  (900, .known 511), (673, .known 510), (673, .known 509), (476, .fixed 508 true)]

def nineOuterRepairCase52_0 : NineOuterCase nineOuterRepairShape52 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP52_0 (lpPass_from_nineFast nineOuterRepairShape52 (shapeKnown 9 nineOuterRepairShape52)
    (outerFixed nineOuterRepairShape52 508 none) nineOuterRepairLP52_0 nineOuterRepairMask52 nineOuterRepairMask52OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
