import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo8 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (6, .score 3), (6, .score 4),
  (28, .score 6), (26, .score 7), (12, .score 9), (55, .union 389 113), (123, .union 390 101),
  (12, .union 399 124), (17, .union 413 110), (261, .union 448 15), (261, .union 448 23), (264, .union 448 27),
  (264, .union 448 29), (264, .union 448 30), (238, .union 448 31), (63, .union 448 71), (66, .union 448 75),
  (66, .union 448 77), (66, .union 448 78), (66, .union 448 83), (66, .union 448 85), (66, .union 448 86),
  (70, .union 448 89), (70, .union 448 90), (70, .union 448 92), (123, .union 448 99), (123, .union 448 102),
  (65, .union 448 103), (127, .union 448 105), (127, .union 448 106), (70, .union 448 107), (127, .union 448 108),
  (70, .union 448 109), (72, .union 448 113), (127, .union 448 114), (70, .union 448 115), (127, .union 448 116),
  (70, .union 448 117), (70, .union 448 118), (131, .union 448 120), (74, .union 448 121), (74, .union 448 122),
  (62, .union 448 124), (145, .union 448 393), (145, .union 448 394), (92, .union 448 395), (145, .union 448 396),
  (92, .union 448 397), (92, .union 448 398), (145, .union 448 401), (145, .union 448 402), (92, .union 448 403),
  (145, .union 448 404), (92, .union 448 405), (92, .union 448 406), (141, .union 448 408), (97, .union 448 409),
  (97, .union 448 410), (97, .union 448 412), (8, .union 480 408), (267, .union 1539 448), (267, .union 1541 448),
  (267, .union 1542 448), (241, .union 1543 448), (271, .union 1545 448), (271, .union 1546 448), (245, .union 1547 448),
  (271, .union 1548 448), (245, .union 1549 448), (245, .union 1550 448), (193, .union 1551 448), (271, .union 1553 448),
  (31, .union 1554 391), (240, .union 1554 448), (245, .union 1555 448), (271, .union 1556 448), (245, .union 1557 448),
  (245, .union 1558 448), (193, .union 1559 448), (142, .union 1560 387), (132, .union 1560 448), (250, .union 1561 448),
  (250, .union 1562 448), (198, .union 1563 448), (250, .union 1564 448), (198, .union 1566 448), (49, .union 1567 110),
  (115, .union 1600 448), (18, .union 1601 390), (54, .union 1601 391), (12, .union 1602 407), (17, .union 1602 411),
  (43, .union 1602 448), (3, .union 1603 110), (73, .union 1604 448), (3, .union 1605 448), (3, .union 1606 391),
  (76, .union 1608 448), (8, .union 1609 448), (8, .union 1610 448), (8, .union 1612 448), (76, .union 1616 448),
  (8, .union 1618 448), (8, .union 1620 448), (12, .union 1624 448), (87, .union 1632 389), (47, .union 1632 1565),
  (78, .union 1633 448), (78, .union 1634 448), (78, .union 1636 448), (82, .union 1640 448), (82, .union 1648 448),
  (152, .union 1920 1565), (100, .union 1921 448), (100, .union 1922 448), (21, .union 1923 448), (100, .union 1924 448),
  (21, .union 1925 448), (21, .union 1926 448), (104, .union 1928 448), (27, .union 1929 448), (27, .union 1930 448),
  (27, .union 1932 448), (104, .union 1936 448), (27, .union 1937 448), (27, .union 1938 448), (27, .union 1940 448),
  (32, .union 1944 448), (1100, .known 2047), (858, .known 2046), (858, .known 2045), (858, .known 2043),
  (867, .known 2039), (867, .known 2031), (1000, .known 2015), (169, .fixed 385 false), (169, .fixed 386 false),
  (169, .fixed 388 false), (171, .fixed 392 false), (171, .fixed 400 false), (266, .fixed 1537 false), (266, .fixed 1538 false),
  (266, .fixed 1540 false), (269, .fixed 1544 false), (269, .fixed 1552 false), (258, .fixed 7 false), (261, .fixed 11 false),
  (261, .fixed 13 false), (261, .fixed 14 false), (261, .fixed 19 false), (261, .fixed 21 false), (261, .fixed 22 false),
  (264, .fixed 25 false), (264, .fixed 26 false), (264, .fixed 28 false), (107, .fixed 67 false), (107, .fixed 69 false),
  (107, .fixed 70 false), (110, .fixed 73 false), (110, .fixed 74 false), (110, .fixed 76 false), (110, .fixed 81 false),
  (110, .fixed 82 false), (110, .fixed 84 false), (113, .fixed 88 false), (154, .fixed 97 false), (154, .fixed 98 false),
  (154, .fixed 100 false), (157, .fixed 104 false), (157, .fixed 112 false), (13138, .fixed 448 true)]

def sixTree6Node8 : ShapeUnsat 11 sixTree6Shape sixTree6Fix8 :=
  .leaf sixTree6Combo8 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix8
    sixTree6Combo8 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node8

end UnionClosedBoundary.FiniteMask
