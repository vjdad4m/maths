import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo6 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (10, .score 2), (9, .score 3), (10, .score 4),
  (26, .score 6), (17, .score 7), (11, .score 9), (57, .union 101 27), (9, .union 103 29),
  (104, .union 105 30), (97, .union 113 15), (9, .union 121 23), (9, .union 122 15), (104, .union 391 27),
  (5, .union 397 23), (16, .union 397 71), (24, .union 397 75), (3, .union 398 120), (9, .union 399 110),
  (2, .union 399 115), (104, .union 403 99), (16, .union 406 78), (32, .union 409 31), (17, .union 450 30),
  (27, .union 452 30), (28, .union 480 15), (27, .union 480 397), (30, .union 481 23), (2, .union 481 403),
  (20, .union 482 397), (22, .union 484 397), (31, .union 488 405), (96, .union 1543 102), (49, .union 1543 406),
  (36, .union 1551 412), (124, .union 1555 395), (40, .union 1557 101), (97, .union 1558 114), (9, .union 1558 403),
  (60, .union 1558 480), (17, .union 1559 83), (9, .union 1559 85), (17, .union 1559 89), (29, .union 1559 409),
  (11, .union 1561 410), (74, .union 1562 405), (9, .union 1563 109), (8, .union 1563 115), (67, .union 1563 398),
  (12, .union 1564 27), (104, .union 1564 410), (18, .union 1564 450), (18, .union 1566 107), (46, .union 1566 1551),
  (26, .union 1601 29), (58, .union 1601 1550), (11, .union 1602 411), (27, .union 1602 1555), (46, .union 1602 1557),
  (77, .union 1604 1547), (77, .union 1616 29), (165, .union 1632 1561), (75, .union 1633 1562), (18, .union 1633 1564),
  (48, .union 1634 1549), (31, .union 1636 23), (57, .union 1640 1549), (11, .union 1920 30), (96, .union 1920 108),
  (89, .union 1920 116), (40, .union 1920 406), (15, .union 1920 1564), (45, .union 1921 398), (23, .union 1921 496),
  (28, .union 1921 1549), (72, .union 1921 1565), (28, .union 1922 1550), (85, .union 1922 1608), (34, .union 1922 1634),
  (52, .union 1922 1636), (6, .union 1923 30), (42, .union 1923 1549), (25, .union 1923 1555), (11, .union 1923 1557),
  (10, .union 1923 1634), (9, .union 1924 92), (66, .union 1924 1547), (30, .union 1924 1640), (84, .union 1924 1648),
  (28, .union 1925 464), (6, .union 1925 1640), (70, .union 1926 1557), (28, .union 1926 1921), (52, .union 1928 29),
  (16, .union 1928 77), (104, .union 1928 106), (37, .union 1929 15), (35, .union 1929 456), (94, .union 1930 120),
  (15, .union 1930 1923), (89, .union 1932 23), (9, .union 1932 86), (17, .union 1936 90), (35, .union 1936 449),
  (70, .union 1936 1550), (40, .union 1936 1925), (27, .union 1936 1929), (69, .union 1937 412), (29, .union 1937 1543),
  (54, .union 1938 409), (18, .union 1938 1550), (2, .union 1938 1921), (24, .union 1938 1925), (11, .union 1940 391),
  (42, .union 1940 1547), (25, .union 1940 1928), (10, .union 1940 1929), (60, .union 1944 31), (11, .union 1944 482),
  (27, .union 1944 1562), (8, .union 1984 1566), (1100, .known 2047), (813, .known 2046), (813, .known 2045),
  (795, .known 2043), (813, .known 2039), (796, .known 2031), (1000, .known 2015), (222, .fixed 385 false),
  (222, .fixed 386 false), (216, .fixed 388 false), (222, .fixed 392 false), (216, .fixed 400 false), (260, .fixed 1537 false),
  (260, .fixed 1538 false), (254, .fixed 1540 false), (260, .fixed 1544 false), (255, .fixed 1552 false), (207, .fixed 7 false),
  (213, .fixed 11 false), (207, .fixed 13 false), (207, .fixed 14 false), (208, .fixed 19 false), (202, .fixed 21 false),
  (202, .fixed 22 false), (208, .fixed 25 false), (208, .fixed 26 false), (202, .fixed 28 false), (92, .fixed 67 false),
  (86, .fixed 69 false), (86, .fixed 70 false), (92, .fixed 73 false), (92, .fixed 74 false), (86, .fixed 76 false),
  (86, .fixed 81 false), (86, .fixed 82 false), (80, .fixed 84 false), (86, .fixed 88 false), (154, .fixed 97 false),
  (154, .fixed 98 false), (148, .fixed 100 false), (154, .fixed 104 false), (149, .fixed 112 false), (101, .fixed 448 false),
  (139, .fixed 1600 false), (190, .fixed 387 false), (183, .fixed 389 false), (183, .fixed 390 false), (190, .fixed 393 false),
  (190, .fixed 394 false), (183, .fixed 396 false), (183, .fixed 401 false), (183, .fixed 402 false), (176, .fixed 404 false),
  (183, .fixed 408 false), (240, .fixed 1539 false), (233, .fixed 1541 false), (233, .fixed 1542 false), (240, .fixed 1545 false),
  (240, .fixed 1546 false), (233, .fixed 1548 false), (233, .fixed 1553 false), (233, .fixed 1554 false), (225, .fixed 1556 false),
  (233, .fixed 1560 false)]

def sixTree6Node6 : ShapeUnsat 11 sixTree6Shape sixTree6Fix6 :=
  .leaf sixTree6Combo6 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix6
    sixTree6Combo6 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node6

end UnionClosedBoundary.FiniteMask
