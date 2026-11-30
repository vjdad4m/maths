import CardinalityNineOuterRepair95Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP95_6 : ShapeLPCombo 9 := [
  (9, .score 0), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (61, .union 73 49), (7, .union 73 56), (75, .union 81 56),
  (15, .union 104 25), (9, .union 105 89), (64, .union 137 49), (50, .union 137 81), (82, .union 145 88),
  (15, .union 145 112), (30, .union 168 25), (8, .union 193 41), (82, .union 193 176), (17, .union 224 208),
  (230, .union 249 11), (230, .union 249 19), (188, .union 249 26), (145, .union 249 27), (230, .union 249 35),
  (188, .union 249 42), (145, .union 249 43), (188, .union 249 50), (145, .union 249 51), (91, .union 249 58),
  (230, .union 249 67), (188, .union 249 74), (145, .union 249 75), (188, .union 249 82), (145, .union 249 83),
  (91, .union 249 90), (188, .union 249 98), (145, .union 249 99), (91, .union 249 106), (91, .union 249 114),
  (230, .union 249 131), (188, .union 249 138), (145, .union 249 139), (188, .union 249 146), (145, .union 249 147),
  (91, .union 249 154), (188, .union 249 162), (145, .union 249 163), (91, .union 249 170), (91, .union 249 178),
  (188, .union 249 194), (145, .union 249 195), (91, .union 249 202), (91, .union 249 210), (91, .union 249 226),
  (82, .union 259 152), (9, .union 259 201), (65, .union 259 208), (9, .union 259 209), (65, .union 259 224),
  (124, .union 265 249), (87, .union 266 97), (34, .union 266 193), (67, .union 266 200), (27, .union 267 145),
  (124, .union 273 249), (37, .union 274 97), (11, .union 274 137), (124, .union 274 161), (15, .union 274 200),
  (82, .union 280 249), (9, .union 281 249), (124, .union 289 249), (8, .union 290 25), (56, .union 290 73),
  (7, .union 290 104), (67, .union 290 282), (82, .union 296 249), (9, .union 297 249), (91, .union 298 275),
  (82, .union 304 249), (9, .union 305 249), (9, .union 306 57), (9, .union 306 177), (27, .union 306 267),
  (124, .union 321 249), (60, .union 322 104), (67, .union 322 112), (52, .union 322 168), (9, .union 322 169),
  (9, .union 323 113), (9, .union 323 225), (19, .union 323 282), (31, .union 323 306), (82, .union 328 249),
  (9, .union 329 249), (14, .union 330 306), (82, .union 336 249), (9, .union 337 249), (91, .union 338 267),
  (82, .union 352 249), (9, .union 353 249), (124, .union 385 249), (72, .union 386 25), (116, .union 386 41),
  (9, .union 387 153), (5, .union 387 282), (77, .union 387 330), (55, .union 387 354), (82, .union 392 249),
  (9, .union 393 249), (90, .union 394 291), (1, .union 394 354), (82, .union 400 249), (9, .union 401 249),
  (56, .union 402 291), (35, .union 402 354), (82, .union 416 249), (9, .union 417 249), (14, .union 418 275),
  (77, .union 418 323), (82, .union 448 249), (9, .union 449 249), (41, .union 450 275), (50, .union 450 290),
  (900, .known 511), (645, .known 510), (800, .known 509), (800, .known 507), (4921, .fixed 251 false),
  (830, .fixed 505 false), (564, .fixed 508 true), (7327, .fixed 249 true)]

def nineOuterRepairCase95_6 : NineOuterCase nineOuterRepairShape95 where
  d := 508
  a := (some 249)
  proof := .leaf nineOuterRepairLP95_6 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 508 (some 249)) nineOuterRepairLP95_6 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
