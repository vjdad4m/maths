import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo9 : ShapeLPCombo 11 := [
  (19, .score 0), (5, .score 1), (6, .score 2), (6, .score 3), (5, .score 4),
  (33, .score 6), (14, .score 7), (13, .score 9), (36, .union 78 31), (179, .union 97 15),
  (184, .union 97 23), (184, .union 97 27), (179, .union 97 29), (306, .union 97 30), (106, .union 102 97),
  (92, .union 106 97), (99, .union 108 97), (13, .union 110 97), (14, .union 112 106), (112, .union 114 97),
  (93, .union 116 97), (106, .union 120 97), (14, .union 124 97), (159, .union 387 97), (153, .union 389 97),
  (274, .union 390 97), (5, .union 390 104), (75, .union 391 97), (2, .union 391 116), (153, .union 393 97),
  (280, .union 394 97), (69, .union 395 97), (51, .union 395 118), (29, .union 396 90), (245, .union 396 97),
  (113, .union 397 97), (268, .union 398 97), (59, .union 399 115), (158, .union 401 97), (285, .union 402 97),
  (31, .union 403 90), (28, .union 403 92), (55, .union 403 97), (12, .union 403 118), (280, .union 404 97),
  (43, .union 405 86), (6, .union 405 92), (70, .union 405 97), (275, .union 406 97), (232, .union 408 97),
  (37, .union 408 104), (10, .union 408 112), (117, .union 409 97), (2, .union 409 100), (275, .union 410 97),
  (268, .union 412 97), (44, .union 413 110), (15, .union 413 121), (14, .union 414 103), (54, .union 448 31),
  (19, .union 448 78), (34, .union 450 97), (29, .union 452 97), (29, .union 456 97), (34, .union 464 97),
  (62, .union 480 31), (18, .union 480 92), (2, .union 482 92), (29, .union 482 97), (48, .union 484 97),
  (30, .union 496 97), (168, .union 1539 97), (163, .union 1541 97), (233, .union 1542 97), (13, .union 1542 112),
  (1, .union 1542 390), (43, .union 1542 391), (100, .union 1543 97), (32, .union 1543 104), (163, .union 1545 97),
  (265, .union 1546 97), (25, .union 1546 98), (68, .union 1547 97), (36, .union 1547 100), (2, .union 1547 108),
  (27, .union 1547 112), (284, .union 1548 97), (58, .union 1549 97), (57, .union 1549 98), (11, .union 1549 116),
  (281, .union 1550 97), (73, .union 1551 97), (168, .union 1553 97), (185, .union 1554 97), (18, .union 1554 98),
  (91, .union 1554 100), (139, .union 1555 97), (202, .union 1556 97), (55, .union 1556 104), (33, .union 1556 112),
  (132, .union 1557 97), (287, .union 1558 97), (81, .union 1559 97), (257, .union 1560 97), (33, .union 1560 112),
  (77, .union 1561 97), (31, .union 1561 98), (24, .union 1561 488), (287, .union 1562 97), (81, .union 1563 97),
  (280, .union 1564 97), (256, .union 1566 97), (81, .union 1600 97), (44, .union 1602 411), (17, .union 1604 97),
  (22, .union 1604 407), (17, .union 1608 97), (22, .union 1608 411), (44, .union 1616 407), (17, .union 1632 86),
  (73, .union 1632 1565), (39, .union 1634 97), (4, .union 1634 112), (36, .union 1636 97), (36, .union 1640 97),
  (40, .union 1648 97), (2, .union 1648 98), (264, .union 1920 97), (100, .union 1921 97), (255, .union 1922 97),
  (43, .union 1923 97), (248, .union 1924 97), (35, .union 1925 97), (219, .union 1926 97), (248, .union 1928 97),
  (35, .union 1929 97), (219, .union 1930 97), (211, .union 1932 97), (255, .union 1936 97), (43, .union 1937 97),
  (226, .union 1938 97), (218, .union 1940 97), (218, .union 1944 97), (168, .union 1946 122), (42, .union 1948 124),
  (1100, .known 2047), (597, .known 2046), (893, .known 2045), (881, .known 2043), (881, .known 2039),
  (893, .known 2031), (1000, .known 2015), (170, .fixed 385 false), (269, .fixed 386 false), (264, .fixed 388 false),
  (264, .fixed 392 false), (268, .fixed 400 false), (178, .fixed 1537 false), (276, .fixed 1538 false), (272, .fixed 1540 false),
  (272, .fixed 1544 false), (276, .fixed 1552 false), (190, .fixed 7 false), (190, .fixed 11 false), (186, .fixed 13 false),
  (285, .fixed 14 false), (194, .fixed 19 false), (190, .fixed 21 false), (289, .fixed 22 false), (190, .fixed 25 false),
  (289, .fixed 26 false), (285, .fixed 28 false), (94, .fixed 70 false), (94, .fixed 74 false), (89, .fixed 76 false),
  (98, .fixed 82 false), (94, .fixed 84 false), (94, .fixed 88 false), (13058, .fixed 97 true)]

def sixTree6Node9 : ShapeUnsat 11 sixTree6Shape sixTree6Fix9 :=
  .leaf sixTree6Combo9 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix9
    sixTree6Combo9 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node9

end UnionClosedBoundary.FiniteMask
