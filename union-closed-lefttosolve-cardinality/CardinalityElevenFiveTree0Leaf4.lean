import CardinalityElevenFiveTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree0Combo4 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (25, .score 5), (14, .score 7), (10, .score 9), (31, .union 99 15), (109, .union 99 23),
  (21, .union 99 27), (178, .union 99 29), (59, .union 99 30), (149, .union 108 99), (9, .union 109 99),
  (70, .union 116 99), (9, .union 117 99), (7, .union 118 110), (149, .union 120 99), (9, .union 121 99),
  (9, .union 122 99), (93, .union 124 99), (42, .union 387 99), (162, .union 389 99), (170, .union 390 99),
  (177, .union 393 99), (155, .union 394 99), (246, .union 396 99), (128, .union 398 99), (130, .union 401 99),
  (48, .union 401 113), (177, .union 402 99), (16, .union 403 15), (25, .union 403 99), (246, .union 404 99),
  (128, .union 405 99), (128, .union 406 99), (246, .union 408 99), (128, .union 409 99), (128, .union 410 99),
  (212, .union 412 99), (148, .union 480 99), (1, .union 481 99), (8, .union 481 389), (32, .union 484 113),
  (9, .union 504 101), (142, .union 1539 99), (211, .union 1541 99), (66, .union 1542 99), (71, .union 1542 114),
  (30, .union 1542 116), (37, .union 1542 387), (8, .union 1542 389), (150, .union 1545 99), (22, .union 1545 394),
  (5, .union 1545 496), (127, .union 1546 99), (84, .union 1546 397), (240, .union 1548 99), (31, .union 1549 99),
  (31, .union 1549 387), (169, .union 1550 99), (109, .union 1553 99), (42, .union 1553 105), (60, .union 1553 484),
  (168, .union 1554 99), (9, .union 1554 114), (38, .union 1555 391), (44, .union 1555 395), (3, .union 1555 403),
  (279, .union 1556 99), (87, .union 1557 496), (9, .union 1557 500), (73, .union 1557 1547), (110, .union 1558 99),
  (28, .union 1558 1545), (12, .union 1558 1547), (271, .union 1560 99), (9, .union 1560 116), (169, .union 1561 99),
  (80, .union 1562 106), (7, .union 1562 391), (253, .union 1564 99), (99, .union 1565 99), (99, .union 1566 99),
  (38, .union 1632 105), (2, .union 1632 118), (108, .union 1632 1549), (33, .union 1632 1554), (45, .union 1633 31),
  (4, .union 1633 488), (41, .union 1634 116), (8, .union 1634 482), (44, .union 1636 397), (89, .union 1636 488),
  (5, .union 1640 1545), (82, .union 1640 1562), (39, .union 1648 1548), (19, .union 1648 1558), (50, .union 1652 99),
  (80, .union 1920 99), (71, .union 1920 101), (71, .union 1920 1543), (57, .union 1920 1644), (168, .union 1921 99),
  (166, .union 1922 99), (2, .union 1922 110), (252, .union 1924 99), (98, .union 1925 99), (98, .union 1926 99),
  (252, .union 1928 99), (98, .union 1929 99), (98, .union 1930 99), (86, .union 1932 30), (9, .union 1932 492),
  (75, .union 1932 1648), (252, .union 1936 99), (98, .union 1937 99), (98, .union 1938 99), (80, .union 1940 102),
  (14, .union 1940 1543), (46, .union 1940 1640), (57, .union 1940 1656), (63, .union 1944 15), (88, .union 1944 27),
  (33, .union 1944 30), (7, .union 1944 390), (6, .union 1944 1652), (28, .union 2016 99), (28, .union 2016 1932),
  (1100, .known 2047), (692, .known 2046), (692, .known 2045), (852, .known 2043), (852, .known 2039),
  (852, .known 2031), (123, .fixed 97 false), (123, .fixed 98 false), (176, .fixed 100 false), (176, .fixed 104 false),
  (176, .fixed 112 false), (198, .fixed 385 false), (198, .fixed 386 false), (252, .fixed 388 false), (252, .fixed 392 false),
  (252, .fixed 400 false), (224, .fixed 1537 false), (224, .fixed 1538 false), (278, .fixed 1540 false), (278, .fixed 1544 false),
  (278, .fixed 1552 false), (145, .fixed 7 false), (145, .fixed 11 false), (199, .fixed 13 false), (199, .fixed 14 false),
  (145, .fixed 19 false), (199, .fixed 21 false), (199, .fixed 22 false), (199, .fixed 25 false), (199, .fixed 26 false),
  (252, .fixed 28 false), (8195, .fixed 99 true)]

def fiveTree0Node4 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix4 :=
  .leaf fiveTree0Combo4 (lpPass_from_binaryGeneric fiveTree0Shape (shapeKnown 11 fiveTree0Shape) fiveTree0Fix4
    fiveTree0Combo4 fiveTree0Slots fiveTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree0Node4

end UnionClosedBoundary.FiniteMask
