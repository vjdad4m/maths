import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo14 : ShapeLPCombo 11 := [
  (9, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (32, .score 6), (17, .score 8), (13, .score 9), (221, .union 97 15), (116, .union 97 23),
  (221, .union 97 27), (221, .union 97 29), (108, .union 97 30), (141, .union 97 31), (20, .union 97 92),
  (38, .union 100 30), (56, .union 102 97), (85, .union 106 97), (11, .union 108 97), (11, .union 114 97),
  (11, .union 116 97), (11, .union 120 97), (136, .union 263 97), (136, .union 267 97), (136, .union 269 97),
  (156, .union 270 97), (136, .union 275 97), (136, .union 277 97), (156, .union 278 97), (76, .union 279 97),
  (136, .union 281 97), (156, .union 282 97), (76, .union 283 97), (156, .union 284 97), (76, .union 285 97),
  (25, .union 286 111), (145, .union 386 97), (145, .union 388 97), (128, .union 390 97), (155, .union 391 97),
  (145, .union 392 97), (127, .union 394 97), (155, .union 395 97), (130, .union 396 97), (153, .union 397 97),
  (179, .union 398 97), (80, .union 399 97), (90, .union 400 97), (55, .union 401 97), (221, .union 402 97),
  (12, .union 403 23), (62, .union 403 97), (23, .union 404 31), (189, .union 404 97), (39, .union 405 23),
  (94, .union 405 97), (179, .union 406 97), (132, .union 407 97), (128, .union 408 97), (155, .union 409 97),
  (179, .union 410 97), (80, .union 411 97), (179, .union 412 97), (80, .union 413 111), (84, .union 414 125),
  (149, .union 1537 389), (91, .union 1537 401), (88, .union 1538 388), (93, .union 1538 390), (75, .union 1538 392),
  (11, .union 1539 322), (115, .union 1539 385), (34, .union 1539 386), (70, .union 1539 396), (15, .union 1540 31),
  (20, .union 1540 78), (20, .union 1540 86), (11, .union 1540 114), (13, .union 1540 118), (54, .union 1540 120),
  (19, .union 1541 120), (13, .union 1541 124), (8, .union 1541 387), (8, .union 1541 396), (69, .union 1542 97),
  (45, .union 1542 112), (65, .union 1542 113), (70, .union 1542 403), (165, .union 1543 97), (13, .union 1543 105),
  (13, .union 1543 396), (65, .union 1544 99), (44, .union 1544 103), (73, .union 1544 116), (22, .union 1544 405),
  (85, .union 1545 98), (82, .union 1545 112), (63, .union 1545 114), (8, .union 1546 393), (93, .union 1546 394),
  (10, .union 1546 403), (65, .union 1546 480), (13, .union 1547 122), (38, .union 1547 123), (134, .union 1548 97),
  (43, .union 1548 98), (49, .union 1548 401), (100, .union 1549 97), (55, .union 1549 386), (215, .union 1550 97),
  (122, .union 1551 97), (20, .union 1552 90), (74, .union 1552 107), (74, .union 1552 108), (13, .union 1552 110),
  (67, .union 1552 123), (8, .union 1552 387), (29, .union 1553 102), (128, .union 1553 104), (41, .union 1553 125),
  (8, .union 1553 404), (96, .union 1554 97), (89, .union 1554 100), (65, .union 1554 101), (138, .union 1555 97),
  (52, .union 1555 105), (235, .union 1556 97), (15, .union 1556 1547), (74, .union 1557 1546), (53, .union 1557 1547),
  (16, .union 1558 387), (151, .union 1558 393), (47, .union 1558 1547), (11, .union 1559 336), (52, .union 1559 389),
  (51, .union 1559 1544), (14, .union 1560 392), (143, .union 1560 400), (93, .union 1560 408), (128, .union 1561 387),
  (11, .union 1562 328), (181, .union 1562 1541), (122, .union 1563 1540), (11, .union 1564 324), (62, .union 1564 352),
  (42, .union 1564 393), (6, .union 1564 401), (52, .union 1564 448), (41, .union 1565 387), (103, .union 1566 385),
  (2, .union 1566 397), (9, .union 1566 448), (584, .union 1567 97), (62, .union 1600 1557), (23, .union 1600 1562),
  (9, .union 1601 1566), (7, .union 1602 1561), (22, .union 1602 1564), (2, .union 1604 1557), (8, .union 1604 1559),
  (19, .union 1604 1561), (29, .union 1608 1561), (29, .union 1616 30), (29, .union 1632 23), (65, .union 1632 30),
  (24, .union 1634 1548), (24, .union 1636 23), (24, .union 1640 1553), (24, .union 1648 1547), (80, .union 1792 97),
  (81, .union 1792 1565), (28, .union 1792 1566), (145, .union 1793 97), (165, .union 1794 97), (87, .union 1795 97),
  (165, .union 1796 97), (87, .union 1797 97), (111, .union 1798 97), (165, .union 1800 97), (87, .union 1801 97),
  (111, .union 1802 97), (111, .union 1804 97), (165, .union 1808 97), (87, .union 1809 97), (111, .union 1810 97),
  (76, .union 1812 271), (35, .union 1812 1549), (111, .union 1816 97), (129, .union 1920 97), (75, .union 1920 286),
  (25, .union 1920 414), (138, .union 1921 97), (8, .union 1921 1561), (20, .union 1921 1564), (190, .union 1922 97),
  (242, .union 1923 97), (190, .union 1924 97), (242, .union 1925 97), (303, .union 1926 97), (190, .union 1928 97),
  (94, .union 1929 97), (290, .union 1930 97), (122, .union 1932 97), (190, .union 1936 97), (185, .union 1937 97),
  (122, .union 1938 97), (122, .union 1940 97), (372, .union 1944 97), (1100, .known 2047), (802, .known 2046),
  (849, .known 2045), (849, .known 2043), (849, .known 2039), (849, .known 2031), (1000, .known 2015),
  (1000, .known 1919), (62, .fixed 67 false), (62, .fixed 69 false), (77, .fixed 70 false), (62, .fixed 73 false),
  (77, .fixed 74 false), (77, .fixed 76 false), (62, .fixed 81 false), (77, .fixed 82 false), (77, .fixed 84 false),
  (77, .fixed 88 false), (167, .fixed 259 false), (167, .fixed 261 false), (183, .fixed 262 false), (167, .fixed 265 false),
  (183, .fixed 266 false), (183, .fixed 268 false), (167, .fixed 273 false), (183, .fixed 274 false), (183, .fixed 276 false),
  (183, .fixed 280 false), (233, .fixed 7 false), (233, .fixed 11 false), (233, .fixed 13 false), (249, .fixed 14 false),
  (233, .fixed 19 false), (233, .fixed 21 false), (249, .fixed 22 false), (233, .fixed 25 false), (249, .fixed 26 false),
  (249, .fixed 28 false), (12842, .fixed 97 true)]

def sevenTree8Node14 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix14 :=
  .leaf sevenTree8Combo14 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix14
    sevenTree8Combo14 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node14

end UnionClosedBoundary.FiniteMask
