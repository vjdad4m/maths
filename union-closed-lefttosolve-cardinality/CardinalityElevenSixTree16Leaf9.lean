import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo9 : ShapeLPCombo 11 := [
  (13, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (17, .score 5),
  (20, .score 7), (20, .score 8), (13, .score 9), (98, .union 46 43), (24, .union 139 45),
  (61, .union 139 60), (13, .union 141 51), (129, .union 142 39), (22, .union 172 15), (63, .union 180 45),
  (68, .union 182 15), (68, .union 186 15), (9, .union 269 177), (2, .union 269 184), (71, .union 310 15),
  (182, .union 385 47), (136, .union 385 51), (181, .union 385 53), (248, .union 385 54), (181, .union 385 57),
  (248, .union 385 58), (96, .union 385 135), (83, .union 385 141), (16, .union 385 142), (43, .union 385 143),
  (141, .union 385 176), (33, .union 385 178), (32, .union 385 184), (20, .union 385 263), (82, .union 385 267),
  (160, .union 385 270), (31, .union 385 305), (118, .union 385 306), (106, .union 385 308), (74, .union 385 312),
  (71, .union 385 314), (71, .union 385 316), (77, .union 388 304), (33, .union 394 385), (33, .union 396 385),
  (1, .union 416 385), (17, .union 448 142), (40, .union 448 177), (18, .union 449 263), (61, .union 450 263),
  (29, .union 454 385), (11, .union 456 139), (29, .union 458 385), (29, .union 460 385), (219, .union 1537 385),
  (271, .union 1538 385), (113, .union 1539 60), (64, .union 1539 178), (40, .union 1539 269), (271, .union 1540 385),
  (8, .union 1541 51), (8, .union 1541 60), (82, .union 1541 184), (74, .union 1541 456), (35, .union 1542 269),
  (160, .union 1542 385), (4, .union 1542 386), (85, .union 1542 452), (190, .union 1543 385), (177, .union 1544 385),
  (73, .union 1544 386), (21, .union 1544 390), (21, .union 1545 305), (44, .union 1545 312), (58, .union 1545 385),
  (20, .union 1545 448), (283, .union 1546 385), (16, .union 1547 267), (13, .union 1547 269), (12, .union 1547 308),
  (66, .union 1548 304), (175, .union 1548 385), (12, .union 1548 390), (30, .union 1548 392), (190, .union 1549 385),
  (272, .union 1550 385), (142, .union 1551 385), (195, .union 1568 385), (118, .union 1569 385), (185, .union 1570 385),
  (71, .union 1571 385), (185, .union 1572 385), (71, .union 1573 385), (152, .union 1574 385), (185, .union 1576 385),
  (71, .union 1577 385), (152, .union 1578 385), (152, .union 1580 385), (198, .union 1584 385), (133, .union 1585 385),
  (215, .union 1586 385), (215, .union 1588 385), (74, .union 1589 385), (171, .union 1590 385), (215, .union 1592 385),
  (171, .union 1594 385), (171, .union 1596 385), (169, .union 1664 385), (39, .union 1665 1584), (19, .union 1666 178),
  (31, .union 1666 180), (36, .union 1666 294), (41, .union 1666 448), (24, .union 1666 450), (29, .union 1667 43),
  (2, .union 1668 43), (150, .union 1668 1547), (29, .union 1669 46), (6, .union 1670 45), (90, .union 1670 63),
  (15, .union 1670 385), (5, .union 1672 270), (34, .union 1672 298), (47, .union 1672 392), (29, .union 1673 60),
  (24, .union 1674 51), (82, .union 1674 385), (23, .union 1676 60), (21, .union 1676 180), (67, .union 1676 300),
  (48, .union 1678 385), (8, .union 1696 385), (46, .union 1696 1665), (54, .union 1712 385), (171, .union 1792 385),
  (87, .union 1793 385), (14, .union 1794 60), (45, .union 1794 1541), (29, .union 1794 1545), (66, .union 1794 1672),
  (32, .union 1795 298), (63, .union 1796 46), (46, .union 1796 271), (45, .union 1796 1545), (4, .union 1797 1674),
  (114, .union 1798 62), (112, .union 1800 61), (42, .union 1800 1593), (32, .union 1801 1593), (102, .union 1802 62),
  (12, .union 1802 1797), (114, .union 1804 55), (51, .union 1806 385), (56, .union 1824 385), (57, .union 1840 385),
  (12, .union 1920 62), (10, .union 1920 172), (33, .union 1921 55), (147, .union 1921 59), (35, .union 1921 61),
  (64, .union 1921 166), (64, .union 1921 170), (33, .union 1921 172), (68, .union 1921 188), (74, .union 1921 1587),
  (6, .union 1923 46), (30, .union 1923 294), (36, .union 1925 45), (16, .union 1984 1797), (1100, .known 2047),
  (724, .known 2046), (880, .known 2045), (880, .known 2043), (880, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (125, .fixed 131 false), (125, .fixed 133 false), (177, .fixed 134 false), (125, .fixed 137 false),
  (177, .fixed 138 false), (177, .fixed 140 false), (127, .fixed 259 false), (127, .fixed 261 false), (179, .fixed 262 false),
  (127, .fixed 265 false), (179, .fixed 266 false), (179, .fixed 268 false), (49, .fixed 161 false), (101, .fixed 162 false),
  (101, .fixed 164 false), (101, .fixed 168 false), (51, .fixed 289 false), (103, .fixed 290 false), (103, .fixed 292 false),
  (103, .fixed 296 false), (152, .fixed 35 false), (152, .fixed 37 false), (204, .fixed 38 false), (152, .fixed 41 false),
  (204, .fixed 42 false), (204, .fixed 44 false), (228, .fixed 7 false), (228, .fixed 11 false), (228, .fixed 13 false),
  (280, .fixed 14 false), (192, .fixed 49 false), (244, .fixed 50 false), (244, .fixed 52 false), (244, .fixed 56 false),
  (8789, .fixed 385 true)]

def sixTree16Node9 : ShapeUnsat 11 sixTree16Shape sixTree16Fix9 :=
  .leaf sixTree16Combo9 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix9
    sixTree16Combo9 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node9

end UnionClosedBoundary.FiniteMask
