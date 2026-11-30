import CardinalityElevenFiveTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree0Combo3 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (19, .score 5), (19, .score 7), (19, .score 9), (83, .union 109 30), (56, .union 115 110),
  (48, .union 395 110), (56, .union 395 122), (90, .union 398 107), (14, .union 403 398), (48, .union 406 122),
  (56, .union 406 124), (48, .union 409 115), (48, .union 410 124), (19, .union 412 27), (12, .union 412 403),
  (74, .union 480 412), (77, .union 481 118), (78, .union 482 30), (14, .union 482 481), (9, .union 488 15),
  (12, .union 488 23), (21, .union 488 109), (27, .union 488 118), (8, .union 488 410), (14, .union 488 484),
  (56, .union 1543 409), (48, .union 1543 410), (104, .union 1547 405), (26, .union 1549 391), (78, .union 1549 403),
  (104, .union 1550 103), (23, .union 1555 31), (82, .union 1555 397), (23, .union 1557 397), (104, .union 1558 117),
  (12, .union 1561 30), (92, .union 1561 496), (104, .union 1562 121), (90, .union 1564 480), (164, .union 1632 15),
  (78, .union 1633 391), (73, .union 1634 27), (10, .union 1634 30), (10, .union 1634 31), (14, .union 1636 107),
  (78, .union 1636 484), (14, .union 1640 1633), (11, .union 1648 15), (82, .union 1648 1557), (79, .union 1920 23),
  (84, .union 1920 31), (91, .union 1921 29), (1, .union 1921 481), (14, .union 1922 1564), (78, .union 1922 1640),
  (92, .union 1924 29), (92, .union 1928 23), (92, .union 1936 27), (1100, .known 2047), (815, .known 2046),
  (815, .known 2045), (815, .known 2043), (815, .known 2039), (815, .known 2031), (208, .fixed 97 false),
  (208, .fixed 98 false), (208, .fixed 100 false), (208, .fixed 104 false), (208, .fixed 112 false), (208, .fixed 385 false),
  (208, .fixed 386 false), (208, .fixed 388 false), (208, .fixed 392 false), (208, .fixed 400 false), (208, .fixed 1537 false),
  (208, .fixed 1538 false), (208, .fixed 1540 false), (208, .fixed 1544 false), (208, .fixed 1552 false), (215, .fixed 7 false),
  (215, .fixed 11 false), (215, .fixed 13 false), (215, .fixed 14 false), (215, .fixed 19 false), (215, .fixed 21 false),
  (215, .fixed 22 false), (215, .fixed 25 false), (215, .fixed 26 false), (215, .fixed 28 false), (174, .fixed 99 false),
  (174, .fixed 101 false), (174, .fixed 102 false), (174, .fixed 105 false), (174, .fixed 106 false), (174, .fixed 108 false),
  (174, .fixed 113 false), (174, .fixed 114 false), (174, .fixed 116 false), (174, .fixed 120 false), (174, .fixed 387 false),
  (174, .fixed 389 false), (174, .fixed 390 false), (174, .fixed 393 false), (174, .fixed 394 false), (174, .fixed 396 false),
  (174, .fixed 401 false), (174, .fixed 402 false), (174, .fixed 404 false), (174, .fixed 408 false), (174, .fixed 1539 false),
  (174, .fixed 1541 false), (174, .fixed 1542 false), (174, .fixed 1545 false), (174, .fixed 1546 false), (174, .fixed 1548 false),
  (174, .fixed 1553 false), (174, .fixed 1554 false), (174, .fixed 1556 false), (174, .fixed 1560 false)]

def fiveTree0Node3 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix3 :=
  .leaf fiveTree0Combo3 (lpPass_from_binaryGeneric fiveTree0Shape (shapeKnown 11 fiveTree0Shape) fiveTree0Fix3
    fiveTree0Combo3 fiveTree0Slots fiveTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree0Node3

end UnionClosedBoundary.FiniteMask
