import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo11 : ShapeLPCombo 11 := [
  (16, .score 0), (15, .score 1), (15, .score 2), (7, .score 3), (7, .score 4),
  (17, .score 6), (13, .score 7), (9, .score 9), (67, .union 30 7), (59, .union 69 7),
  (13, .union 70 26), (57, .union 73 7), (63, .union 73 26), (124, .union 74 7), (23, .union 81 26),
  (124, .union 82 7), (57, .union 84 7), (68, .union 88 7), (86, .union 88 21), (74, .union 89 7),
  (85, .union 90 7), (85, .union 92 7), (46, .union 97 7), (23, .union 97 26), (3, .union 98 14),
  (68, .union 98 25), (101, .union 98 28), (61, .union 101 7), (3, .union 102 22), (77, .union 104 7),
  (146, .union 106 7), (11, .union 108 13), (223, .union 112 7), (9, .union 112 21), (57, .union 113 13),
  (2, .union 113 21), (25, .union 113 29), (224, .union 120 7), (46, .union 121 7), (36, .union 122 7),
  (20, .union 122 11), (61, .union 124 7), (96, .union 387 114), (75, .union 389 97), (140, .union 393 7),
  (22, .union 393 19), (12, .union 393 28), (96, .union 394 81), (32, .union 395 7), (20, .union 396 29),
  (77, .union 396 105), (3, .union 398 114), (16, .union 402 25), (124, .union 402 76), (32, .union 403 7),
  (140, .union 404 7), (29, .union 404 114), (32, .union 405 67), (259, .union 408 7), (14, .union 409 7),
  (19, .union 409 26), (2, .union 410 11), (8, .union 410 22), (33, .union 410 28), (35, .union 412 7),
  (27, .union 412 401), (9, .union 412 410), (187, .union 448 7), (33, .union 449 7), (24, .union 449 21),
  (87, .union 452 7), (165, .union 456 7), (13, .union 457 7), (21, .union 458 7), (21, .union 460 7),
  (165, .union 464 7), (13, .union 465 7), (21, .union 466 7), (21, .union 468 7), (116, .union 472 7),
  (83, .union 480 7), (132, .union 480 14), (11, .union 480 21), (88, .union 481 7), (96, .union 482 7),
  (96, .union 484 7), (191, .union 488 7), (16, .union 490 7), (191, .union 496 7), (16, .union 500 7),
  (129, .union 504 7), (135, .union 1539 104), (26, .union 1541 84), (31, .union 1541 88), (77, .union 1541 401),
  (5, .union 1542 113), (95, .union 1542 409), (105, .union 1545 108), (23, .union 1546 97), (30, .union 1547 7),
  (40, .union 1547 406), (4, .union 1548 25), (15, .union 1548 100), (27, .union 1548 116), (4, .union 1548 122),
  (43, .union 1548 390), (16, .union 1548 394), (70, .union 1548 401), (40, .union 1548 402), (17, .union 1549 114),
  (87, .union 1550 7), (12, .union 1553 102), (20, .union 1553 104), (119, .union 1553 116), (46, .union 1553 396),
  (11, .union 1553 404), (157, .union 1554 100), (62, .union 1554 105), (79, .union 1555 7), (50, .union 1556 113),
  (38, .union 1557 7), (41, .union 1557 84), (83, .union 1558 410), (123, .union 1560 7), (61, .union 1560 99),
  (52, .union 1560 102), (18, .union 1560 121), (40, .union 1561 390), (64, .union 1561 412), (121, .union 1562 7),
  (29, .union 1562 108), (28, .union 1562 397), (4, .union 1562 1553), (68, .union 1564 394), (87, .union 1564 450),
  (213, .union 1600 7), (4, .union 1600 1558), (38, .union 1601 7), (9, .union 1601 28), (71, .union 1601 1556),
  (20, .union 1602 390), (17, .union 1602 1560), (70, .union 1602 1561), (6, .union 1602 1566), (126, .union 1604 22),
  (204, .union 1608 7), (60, .union 1609 7), (68, .union 1610 7), (68, .union 1612 7), (204, .union 1616 7),
  (60, .union 1617 7), (68, .union 1618 7), (68, .union 1620 7), (163, .union 1624 7), (202, .union 1632 7),
  (63, .union 1632 13), (96, .union 1633 7), (38, .union 1633 396), (104, .union 1634 25), (10, .union 1634 1545),
  (27, .union 1634 1560), (41, .union 1636 1542), (101, .union 1636 1546), (238, .union 1640 7), (62, .union 1641 7),
  (71, .union 1642 7), (89, .union 1644 7), (238, .union 1648 7), (62, .union 1649 7), (71, .union 1650 7),
  (71, .union 1652 7), (184, .union 1656 7), (109, .union 1920 11), (1, .union 1920 14), (109, .union 1920 19),
  (7, .union 1920 78), (38, .union 1920 398), (22, .union 1920 449), (12, .union 1920 1549), (1, .union 1920 1634),
  (151, .union 1921 7), (27, .union 1921 1564), (41, .union 1922 28), (27, .union 1922 67), (7, .union 1922 86),
  (98, .union 1922 1556), (13, .union 1922 1602), (88, .union 1924 7), (97, .union 1924 1545), (10, .union 1926 29),
  (149, .union 1928 7), (94, .union 1928 27), (39, .union 1928 29), (16, .union 1929 23), (57, .union 1929 26),
  (33, .union 1929 30), (4, .union 1929 89), (2, .union 1929 449), (122, .union 1930 7), (122, .union 1932 7),
  (265, .union 1936 7), (16, .union 1936 15), (18, .union 1937 389), (95, .union 1937 1546), (18, .union 1938 7),
  (51, .union 1938 70), (4, .union 1938 397), (50, .union 1938 1549), (110, .union 1940 7), (3, .union 1940 389),
  (9, .union 1940 1547), (235, .union 1944 7), (21, .union 1945 121), (32, .union 1946 122), (32, .union 1948 124),
  (167, .union 1984 7), (100, .union 1992 7), (100, .union 2000 7), (188, .union 2016 7), (1100, .known 2047),
  (660, .known 2046), (676, .known 2045), (676, .known 2043), (858, .known 2039), (858, .known 2031),
  (1000, .known 2015), (194, .fixed 385 false), (199, .fixed 386 false), (199, .fixed 388 false), (260, .fixed 392 false),
  (260, .fixed 400 false), (224, .fixed 1537 false), (229, .fixed 1538 false), (229, .fixed 1540 false), (290, .fixed 1544 false),
  (290, .fixed 1552 false), (8957, .fixed 7 true)]

def sixTree6Node11 : ShapeUnsat 11 sixTree6Shape sixTree6Fix11 :=
  .leaf sixTree6Combo11 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix11
    sixTree6Combo11 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node11

end UnionClosedBoundary.FiniteMask
