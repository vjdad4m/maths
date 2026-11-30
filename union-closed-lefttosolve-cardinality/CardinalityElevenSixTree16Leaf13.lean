import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo13 : ShapeLPCombo 11 := [
  (13, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (27, .score 5),
  (20, .score 7), (13, .score 8), (8, .score 9), (12, .union 44 43), (42, .union 46 15),
  (16, .union 55 42), (16, .union 59 46), (16, .union 61 42), (67, .union 62 13), (22, .union 62 45),
  (30, .union 135 49), (30, .union 135 53), (120, .union 142 38), (10, .union 142 42), (204, .union 161 7),
  (204, .union 161 11), (96, .union 161 13), (265, .union 161 14), (69, .union 161 15), (73, .union 161 35),
  (73, .union 161 37), (73, .union 161 41), (108, .union 161 44), (165, .union 161 50), (63, .union 161 51),
  (165, .union 161 52), (25, .union 161 53), (140, .union 161 54), (144, .union 161 56), (80, .union 161 57),
  (140, .union 161 58), (140, .union 161 60), (64, .union 161 63), (25, .union 162 161), (25, .union 164 161),
  (27, .union 168 161), (60, .union 176 42), (10, .union 176 43), (18, .union 178 161), (18, .union 180 46),
  (18, .union 184 161), (22, .union 185 39), (18, .union 185 42), (6, .union 185 46), (82, .union 263 139),
  (16, .union 269 142), (27, .union 294 181), (27, .union 298 179), (11, .union 310 185), (22, .union 314 161),
  (22, .union 316 161), (46, .union 386 141), (33, .union 388 13), (26, .union 389 135), (14, .union 390 7),
  (4, .union 390 263), (21, .union 392 56), (7, .union 392 304), (29, .union 398 181), (98, .union 448 15),
  (47, .union 448 267), (14, .union 451 11), (4, .union 454 139), (21, .union 460 13), (40, .union 460 141),
  (35, .union 1537 267), (89, .union 1537 304), (25, .union 1538 53), (68, .union 1538 312), (88, .union 1538 388),
  (48, .union 1538 450), (22, .union 1538 453), (39, .union 1538 460), (80, .union 1539 386), (73, .union 1539 390),
  (100, .union 1539 450), (147, .union 1540 270), (84, .union 1540 306), (12, .union 1540 451), (4, .union 1540 453),
  (31, .union 1541 393), (96, .union 1541 452), (26, .union 1541 457), (100, .union 1541 458), (46, .union 1543 263),
  (24, .union 1544 143), (83, .union 1544 269), (2, .union 1544 304), (88, .union 1544 449), (93, .union 1544 456),
  (16, .union 1545 312), (5, .union 1545 389), (96, .union 1545 454), (12, .union 1545 456), (17, .union 1546 51),
  (71, .union 1546 267), (30, .union 1546 289), (77, .union 1546 290), (5, .union 1546 388), (91, .union 1546 396),
  (69, .union 1547 292), (88, .union 1548 49), (80, .union 1548 385), (11, .union 1548 392), (54, .union 1549 269),
  (63, .union 1550 270), (8, .union 1550 292), (77, .union 1550 296), (24, .union 1550 305), (1, .union 1550 306),
  (31, .union 1550 387), (52, .union 1550 452), (25, .union 1550 456), (82, .union 1551 308), (87, .union 1568 392),
  (26, .union 1568 448), (41, .union 1568 1549), (44, .union 1569 185), (16, .union 1569 1546), (7, .union 1569 1550),
  (21, .union 1570 263), (106, .union 1570 1549), (2, .union 1572 308), (93, .union 1572 1543), (32, .union 1572 1547),
  (23, .union 1574 304), (51, .union 1574 1545), (91, .union 1576 394), (19, .union 1576 456), (3, .union 1576 1547),
  (15, .union 1576 1551), (74, .union 1578 1545), (4, .union 1580 270), (51, .union 1580 1537), (5, .union 1580 1546),
  (25, .union 1584 1542), (89, .union 1584 1543), (30, .union 1584 1548), (26, .union 1584 1549), (14, .union 1584 1550),
  (9, .union 1585 1538), (52, .union 1585 1540), (9, .union 1585 1544), (144, .union 1586 1542), (144, .union 1588 1542),
  (43, .union 1589 161), (392, .union 1590 161), (13, .union 1592 1580), (78, .union 1594 1537), (121, .union 1596 161),
  (125, .union 1664 1547), (80, .union 1664 1551), (131, .union 1665 1592), (191, .union 1666 161), (78, .union 1667 161),
  (191, .union 1668 161), (78, .union 1669 161), (152, .union 1670 161), (191, .union 1672 161), (78, .union 1673 161),
  (152, .union 1674 161), (125, .union 1675 161), (152, .union 1676 161), (87, .union 1678 161), (5, .union 1696 161),
  (152, .union 1792 161), (105, .union 1792 1548), (198, .union 1793 161), (258, .union 1794 161), (160, .union 1795 161),
  (258, .union 1796 161), (85, .union 1797 179), (234, .union 1798 161), (143, .union 1799 161), (258, .union 1800 161),
  (160, .union 1801 161), (234, .union 1802 161), (203, .union 1803 161), (338, .union 1804 161), (234, .union 1805 161),
  (393, .union 1806 161), (71, .union 1824 1797), (6, .union 1826 161), (6, .union 1828 161), (6, .union 1832 161),
  (76, .union 1840 161), (105, .union 1920 271), (27, .union 1920 300), (3, .union 1920 1797), (10, .union 1921 310),
  (84, .union 1922 161), (84, .union 1924 161), (95, .union 1926 161), (84, .union 1928 161), (7, .union 1930 185),
  (119, .union 1932 161), (155, .union 1984 161), (3, .union 1985 161), (138, .union 1986 161), (90, .union 1988 161),
  (183, .union 1992 161), (1100, .known 2047), (725, .known 2046), (865, .known 2045), (865, .known 2043),
  (865, .known 2039), (1000, .known 2031), (1000, .known 1983), (123, .fixed 131 false), (123, .fixed 133 false),
  (170, .fixed 134 false), (123, .fixed 137 false), (170, .fixed 138 false), (170, .fixed 140 false), (175, .fixed 259 false),
  (175, .fixed 261 false), (222, .fixed 262 false), (175, .fixed 265 false), (222, .fixed 266 false), (222, .fixed 268 false),
  (8856, .fixed 161 true)]

def sixTree16Node13 : ShapeUnsat 11 sixTree16Shape sixTree16Fix13 :=
  .leaf sixTree16Combo13 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix13
    sixTree16Combo13 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node13

end UnionClosedBoundary.FiniteMask
