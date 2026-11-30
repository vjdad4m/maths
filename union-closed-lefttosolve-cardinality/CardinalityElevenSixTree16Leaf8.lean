import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo8 : ShapeLPCombo 11 := [
  (12, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (21, .score 5),
  (14, .score 7), (12, .score 8), (20, .score 9), (35, .union 139 43), (66, .union 141 46),
  (61, .union 142 39), (18, .union 142 46), (54, .union 166 15), (55, .union 182 15), (62, .union 186 15),
  (26, .union 309 15), (9, .union 310 15), (8, .union 1537 47), (179, .union 1537 54), (185, .union 1537 58),
  (185, .union 1537 60), (87, .union 1537 143), (155, .union 1537 176), (10, .union 1537 177), (119, .union 1537 178),
  (8, .union 1537 179), (119, .union 1537 180), (8, .union 1537 181), (125, .union 1537 184), (15, .union 1537 185),
  (155, .union 1537 263), (160, .union 1537 267), (160, .union 1537 269), (175, .union 1537 270), (36, .union 1537 304),
  (96, .union 1537 305), (134, .union 1537 306), (26, .union 1537 307), (134, .union 1537 308), (140, .union 1537 312),
  (33, .union 1537 313), (80, .union 1537 314), (80, .union 1537 316), (95, .union 1537 387), (95, .union 1537 389),
  (134, .union 1537 390), (101, .union 1537 393), (139, .union 1537 394), (139, .union 1537 396), (69, .union 1537 416),
  (75, .union 1537 432), (129, .union 1537 448), (70, .union 1537 450), (105, .union 1537 451), (175, .union 1537 452),
  (152, .union 1537 454), (20, .union 1537 455), (165, .union 1537 456), (159, .union 1537 458), (29, .union 1537 459),
  (159, .union 1537 460), (29, .union 1537 461), (84, .union 1537 462), (75, .union 1537 480), (80, .union 1537 496),
  (28, .union 1538 53), (69, .union 1538 453), (112, .union 1538 457), (3, .union 1539 177), (9, .union 1539 452),
  (36, .union 1539 453), (51, .union 1540 304), (110, .union 1540 450), (30, .union 1540 456), (9, .union 1541 456),
  (129, .union 1542 57), (42, .union 1542 449), (13, .union 1544 51), (13, .union 1544 53), (67, .union 1544 177),
  (80, .union 1544 304), (19, .union 1544 450), (15, .union 1544 452), (99, .union 1546 53), (77, .union 1546 448),
  (18, .union 1546 449), (127, .union 1548 51), (100, .union 1549 449), (11, .union 1550 448), (93, .union 1568 1543),
  (19, .union 1568 1547), (26, .union 1569 1548), (65, .union 1570 1541), (65, .union 1572 1545), (23, .union 1576 1539),
  (47, .union 1576 1541), (18, .union 1584 1542), (112, .union 1584 1550), (11, .union 1585 1539), (11, .union 1585 1541),
  (68, .union 1586 1537), (68, .union 1588 1537), (71, .union 1592 1537), (4, .union 1592 1540), (17, .union 1664 57),
  (24, .union 1664 270), (72, .union 1664 1547), (16, .union 1664 1550), (15, .union 1664 1551), (60, .union 1666 271),
  (69, .union 1666 294), (20, .union 1667 46), (81, .union 1668 45), (44, .union 1668 271), (4, .union 1668 291),
  (15, .union 1669 46), (67, .union 1670 1545), (46, .union 1672 43), (32, .union 1672 297), (19, .union 1672 300),
  (74, .union 1674 298), (30, .union 1676 293), (12, .union 1676 300), (32, .union 1676 1539), (5, .union 1696 1537),
  (14, .union 1792 39), (134, .union 1792 135), (26, .union 1792 291), (71, .union 1793 142), (35, .union 1793 1665),
  (6, .union 1794 135), (68, .union 1794 141), (43, .union 1794 300), (27, .union 1794 1673), (33, .union 1795 142),
  (5, .union 1795 1669), (110, .union 1796 139), (11, .union 1796 141), (4, .union 1796 297), (1, .union 1796 298),
  (18, .union 1796 1664), (38, .union 1797 1672), (11, .union 1798 62), (15, .union 1798 163), (60, .union 1798 170),
  (31, .union 1799 61), (64, .union 1799 310), (1, .union 1799 391), (88, .union 1800 59), (62, .union 1800 188),
  (1, .union 1800 395), (45, .union 1801 61), (36, .union 1802 62), (56, .union 1802 1665), (88, .union 1803 62),
  (22, .union 1803 391), (50, .union 1804 55), (42, .union 1804 172), (31, .union 1805 55), (11, .union 1805 61),
  (21, .union 1805 169), (31, .union 1805 395), (16, .union 1805 397), (5, .union 1806 165), (20, .union 1824 1537),
  (11, .union 1840 1537), (2, .union 1840 1545), (2, .union 1920 391), (37, .union 1920 1539), (19, .union 1920 1541),
  (17, .union 1920 1545), (1, .union 1920 1546), (9, .union 1920 1547), (12, .union 1922 1537), (31, .union 1924 1537),
  (19, .union 1928 1537), (10, .union 1984 165), (17, .union 1984 172), (16, .union 1984 397), (41, .union 1984 1548),
  (8, .union 1984 1550), (79, .union 1985 398), (5, .union 1986 1544), (5, .union 1988 1545), (14, .union 1992 1540),
  (1100, .known 2047), (757, .known 2046), (847, .known 2045), (847, .known 2043), (860, .known 2039),
  (1000, .known 2031), (1000, .known 1983), (171, .fixed 131 false), (171, .fixed 133 false), (201, .fixed 134 false),
  (175, .fixed 137 false), (205, .fixed 138 false), (205, .fixed 140 false), (182, .fixed 259 false), (182, .fixed 261 false),
  (212, .fixed 262 false), (187, .fixed 265 false), (217, .fixed 266 false), (217, .fixed 268 false), (74, .fixed 161 false),
  (104, .fixed 162 false), (104, .fixed 164 false), (108, .fixed 168 false), (86, .fixed 289 false), (116, .fixed 290 false),
  (116, .fixed 292 false), (120, .fixed 296 false), (121, .fixed 35 false), (121, .fixed 37 false), (150, .fixed 38 false),
  (125, .fixed 41 false), (155, .fixed 42 false), (155, .fixed 44 false), (217, .fixed 7 false), (222, .fixed 11 false),
  (222, .fixed 13 false), (252, .fixed 14 false), (171, .fixed 49 false), (201, .fixed 50 false), (201, .fixed 52 false),
  (206, .fixed 56 false), (136, .fixed 385 false), (166, .fixed 386 false), (166, .fixed 388 false), (170, .fixed 392 false),
  (5014, .fixed 1537 true)]

def sixTree16Node8 : ShapeUnsat 11 sixTree16Shape sixTree16Fix8 :=
  .leaf sixTree16Combo8 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix8
    sixTree16Combo8 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node8

end UnionClosedBoundary.FiniteMask
