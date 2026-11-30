import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo11 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (30, .score 6), (21, .score 8), (8, .score 9), (11, .union 92 29), (1, .union 120 29),
  (69, .union 263 29), (207, .union 352 15), (207, .union 352 23), (207, .union 352 27), (207, .union 352 30),
  (153, .union 352 31), (91, .union 352 267), (91, .union 352 269), (91, .union 352 270), (91, .union 352 275),
  (91, .union 352 277), (91, .union 352 278), (91, .union 352 281), (91, .union 352 282), (91, .union 352 284),
  (22, .union 387 29), (164, .union 393 352), (22, .union 395 390), (2, .union 396 387), (100, .union 398 29),
  (27, .union 399 352), (29, .union 401 390), (34, .union 401 391), (47, .union 404 391), (82, .union 406 389),
  (18, .union 406 391), (215, .union 407 352), (65, .union 408 387), (71, .union 409 395), (3, .union 410 29),
  (74, .union 410 387), (22, .union 410 401), (236, .union 411 352), (278, .union 1539 352), (11, .union 1541 86),
  (3, .union 1541 117), (83, .union 1541 120), (8, .union 1541 396), (84, .union 1541 408), (11, .union 1542 83),
  (11, .union 1542 279), (11, .union 1542 285), (70, .union 1542 401), (34, .union 1542 412), (11, .union 1543 89),
  (69, .union 1543 105), (85, .union 1543 114), (8, .union 1543 390), (85, .union 1545 116), (8, .union 1545 395),
  (123, .union 1545 402), (164, .union 1546 394), (9, .union 1546 403), (64, .union 1546 404), (41, .union 1546 480),
  (100, .union 1547 405), (22, .union 1547 409), (11, .union 1548 75), (32, .union 1548 99), (85, .union 1548 101),
  (51, .union 1548 102), (16, .union 1548 105), (3, .union 1548 107), (3, .union 1548 109), (3, .union 1548 124),
  (8, .union 1548 408), (11, .union 1549 90), (2, .union 1549 102), (3, .union 1549 110), (98, .union 1549 390),
  (41, .union 1549 402), (43, .union 1549 448), (11, .union 1550 71), (3, .union 1550 103), (3, .union 1550 115),
  (3, .union 1550 122), (8, .union 1550 396), (56, .union 1550 397), (53, .union 1550 404), (52, .union 1551 99),
  (11, .union 1553 78), (5, .union 1553 102), (85, .union 1553 106), (3, .union 1553 118), (11, .union 1553 283),
  (8, .union 1553 403), (8, .union 1553 409), (11, .union 1554 77), (11, .union 1554 85), (3, .union 1554 121),
  (8, .union 1554 390), (44, .union 1554 397), (8, .union 1554 408), (125, .union 1555 396), (27, .union 1556 102),
  (85, .union 1556 108), (85, .union 1556 113), (8, .union 1557 401), (83, .union 1557 403), (66, .union 1557 412),
  (240, .union 1558 352), (168, .union 1559 352), (278, .union 1560 352), (240, .union 1561 352), (240, .union 1562 352),
  (168, .union 1563 352), (240, .union 1564 352), (168, .union 1565 352), (168, .union 1566 352), (22, .union 1567 263),
  (11, .union 1567 271), (11, .union 1567 286), (21, .union 1567 396), (17, .union 1600 1547), (115, .union 1600 1555),
  (82, .union 1601 1557), (82, .union 1602 1550), (82, .union 1604 1547), (82, .union 1608 1556), (82, .union 1616 389),
  (39, .union 1632 1543), (116, .union 1632 1551), (11, .union 1633 1542), (78, .union 1633 1554), (89, .union 1634 1541),
  (37, .union 1636 1545), (53, .union 1636 1553), (89, .union 1640 1542), (16, .union 1648 352), (53, .union 1648 1548),
  (21, .union 1648 1550), (194, .union 1792 352), (162, .union 1793 352), (162, .union 1794 352), (56, .union 1795 352),
  (41, .union 1795 1549), (162, .union 1796 352), (97, .union 1797 352), (97, .union 1798 352), (162, .union 1800 352),
  (97, .union 1801 352), (97, .union 1802 352), (97, .union 1804 352), (162, .union 1808 352), (97, .union 1809 352),
  (97, .union 1810 352), (97, .union 1812 352), (56, .union 1816 352), (41, .union 1816 1542), (26, .union 1888 1545),
  (114, .union 1888 1554), (228, .union 1920 352), (3, .union 1920 413), (3, .union 1920 414), (186, .union 1921 352),
  (186, .union 1922 352), (106, .union 1923 352), (186, .union 1924 352), (106, .union 1925 352), (106, .union 1926 352),
  (186, .union 1928 352), (106, .union 1929 352), (270, .union 1930 352), (106, .union 1932 352), (186, .union 1936 352),
  (106, .union 1937 352), (106, .union 1938 352), (106, .union 1940 352), (106, .union 1944 352), (27, .union 2016 1543),
  (19, .union 2016 1547), (15, .union 2016 1548), (95, .union 2016 1553), (1100, .known 2047), (829, .known 2046),
  (829, .known 2045), (829, .known 2043), (829, .known 2039), (829, .known 2031), (1000, .known 2015),
  (1000, .known 1919), (77, .fixed 67 false), (77, .fixed 69 false), (77, .fixed 70 false), (77, .fixed 73 false),
  (77, .fixed 74 false), (77, .fixed 76 false), (77, .fixed 81 false), (77, .fixed 82 false), (77, .fixed 84 false),
  (77, .fixed 88 false), (139, .fixed 259 false), (139, .fixed 261 false), (139, .fixed 262 false), (139, .fixed 265 false),
  (139, .fixed 266 false), (139, .fixed 268 false), (139, .fixed 273 false), (139, .fixed 274 false), (139, .fixed 276 false),
  (139, .fixed 280 false), (229, .fixed 7 false), (229, .fixed 11 false), (229, .fixed 13 false), (229, .fixed 14 false),
  (229, .fixed 19 false), (229, .fixed 21 false), (229, .fixed 22 false), (229, .fixed 25 false), (229, .fixed 26 false),
  (229, .fixed 28 false), (134, .fixed 97 false), (134, .fixed 98 false), (134, .fixed 100 false), (134, .fixed 104 false),
  (134, .fixed 112 false), (196, .fixed 385 false), (196, .fixed 386 false), (196, .fixed 388 false), (196, .fixed 392 false),
  (196, .fixed 400 false), (284, .fixed 1537 false), (284, .fixed 1538 false), (284, .fixed 1540 false), (284, .fixed 1544 false),
  (284, .fixed 1552 false), (8875, .fixed 352 true)]

def sevenTree8Node11 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix11 :=
  .leaf sevenTree8Combo11 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix11
    sevenTree8Combo11 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node11

end UnionClosedBoundary.FiniteMask
