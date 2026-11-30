import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo10 : ShapeLPCombo 11 := [
  (15, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (30, .score 5),
  (12, .score 7), (12, .score 8), (12, .score 9), (58, .union 46 15), (73, .union 49 15),
  (34, .union 54 49), (34, .union 58 49), (33, .union 60 49), (59, .union 62 49), (143, .union 135 49),
  (143, .union 139 49), (144, .union 141 49), (220, .union 142 49), (9, .union 166 15), (9, .union 170 15),
  (9, .union 172 15), (14, .union 176 57), (66, .union 178 49), (67, .union 180 49), (67, .union 184 49),
  (10, .union 263 50), (141, .union 267 49), (141, .union 269 49), (97, .union 270 50), (6, .union 294 15),
  (6, .union 298 15), (6, .union 300 15), (128, .union 385 49), (186, .union 386 49), (92, .union 387 49),
  (187, .union 388 49), (90, .union 389 49), (2, .union 389 58), (168, .union 390 49), (187, .union 392 49),
  (90, .union 393 49), (2, .union 393 52), (168, .union 394 49), (168, .union 396 49), (194, .union 448 49),
  (226, .union 452 49), (102, .union 453 49), (194, .union 454 49), (27, .union 455 49), (226, .union 456 49),
  (102, .union 457 49), (194, .union 458 49), (27, .union 459 49), (195, .union 460 49), (12, .union 461 49),
  (16, .union 461 395), (137, .union 462 49), (131, .union 1537 263), (70, .union 1538 143), (70, .union 1538 176),
  (120, .union 1538 270), (5, .union 1539 304), (64, .union 1539 312), (28, .union 1539 448), (32, .union 1539 449),
  (15, .union 1539 480), (113, .union 1540 56), (83, .union 1540 60), (16, .union 1540 304), (59, .union 1540 449),
  (42, .union 1541 58), (5, .union 1541 308), (29, .union 1541 451), (243, .union 1542 49), (26, .union 1542 57),
  (8, .union 1542 58), (154, .union 1543 450), (82, .union 1544 54), (23, .union 1544 176), (85, .union 1544 304),
  (59, .union 1544 308), (23, .union 1544 416), (15, .union 1545 432), (59, .union 1545 449), (71, .union 1545 450),
  (5, .union 1545 496), (243, .union 1546 49), (33, .union 1546 53), (144, .union 1547 52), (7, .union 1547 53),
  (242, .union 1548 49), (33, .union 1548 56), (2, .union 1548 496), (49, .union 1549 451), (27, .union 1550 50),
  (39, .union 1550 51), (64, .union 1550 306), (10, .union 1550 448), (22, .union 1550 451), (101, .union 1551 49),
  (18, .union 1568 15), (90, .union 1568 1549), (12, .union 1570 1547), (25, .union 1570 1549), (28, .union 1570 1550),
  (66, .union 1572 1550), (57, .union 1576 1539), (9, .union 1576 1543), (94, .union 1584 1541), (30, .union 1584 1545),
  (69, .union 1586 1537), (24, .union 1588 143), (11, .union 1588 1538), (31, .union 1588 1541), (4, .union 1589 391),
  (13, .union 1592 1537), (20, .union 1592 1545), (31, .union 1596 397), (123, .union 1596 398), (191, .union 1664 49),
  (12, .union 1664 50), (31, .union 1664 58), (4, .union 1665 1588), (37, .union 1665 1592), (227, .union 1666 49),
  (98, .union 1667 49), (5, .union 1667 271), (217, .union 1668 49), (11, .union 1668 271), (104, .union 1669 49),
  (196, .union 1670 49), (30, .union 1671 49), (184, .union 1672 49), (104, .union 1673 49), (196, .union 1674 49),
  (30, .union 1675 49), (197, .union 1676 49), (140, .union 1678 49), (46, .union 1792 49), (74, .union 1792 271),
  (111, .union 1792 1665), (149, .union 1793 49), (225, .union 1794 49), (100, .union 1795 49), (225, .union 1796 49),
  (44, .union 1797 1672), (30, .union 1797 1677), (17, .union 1797 1696), (10, .union 1797 1712), (193, .union 1798 49),
  (156, .union 1799 49), (225, .union 1800 49), (101, .union 1801 49), (193, .union 1802 49), (26, .union 1803 49),
  (194, .union 1804 49), (27, .union 1805 49), (236, .union 1806 49), (20, .union 1806 391), (14, .union 1824 395),
  (6, .union 1840 391), (176, .union 1920 49), (152, .union 1921 49), (133, .union 1922 49), (134, .union 1924 49),
  (65, .union 1926 49), (134, .union 1928 49), (65, .union 1930 1596), (66, .union 1932 49), (204, .union 1984 49),
  (39, .union 1985 49), (148, .union 1986 49), (149, .union 1988 49), (149, .union 1992 49), (1100, .known 2047),
  (688, .known 2046), (864, .known 2045), (865, .known 2043), (865, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (168, .fixed 131 false), (168, .fixed 133 false), (227, .fixed 134 false), (168, .fixed 137 false),
  (227, .fixed 138 false), (227, .fixed 140 false), (165, .fixed 259 false), (166, .fixed 261 false), (225, .fixed 262 false),
  (166, .fixed 265 false), (225, .fixed 266 false), (225, .fixed 268 false), (4, .fixed 161 false), (63, .fixed 162 false),
  (63, .fixed 164 false), (63, .fixed 168 false), (2, .fixed 289 false), (61, .fixed 290 false), (61, .fixed 292 false),
  (61, .fixed 296 false), (42, .fixed 35 false), (42, .fixed 37 false), (101, .fixed 38 false), (42, .fixed 41 false),
  (101, .fixed 42 false), (101, .fixed 44 false), (206, .fixed 7 false), (206, .fixed 11 false), (206, .fixed 13 false),
  (265, .fixed 14 false), (10759, .fixed 49 true)]

def sixTree16Node10 : ShapeUnsat 11 sixTree16Shape sixTree16Fix10 :=
  .leaf sixTree16Combo10 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix10
    sixTree16Combo10 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node10

end UnionClosedBoundary.FiniteMask
