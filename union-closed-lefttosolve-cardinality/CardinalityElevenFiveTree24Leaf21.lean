import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo21 : ShapeLPCombo 11 := [
  (18, .score 0), (5, .score 1), (2, .score 2), (3, .score 3), (30, .score 5),
  (27, .score 6), (6, .score 7), (3, .score 8), (8, .score 9), (82, .union 97 7),
  (158, .union 97 11), (237, .union 97 13), (253, .union 97 14), (141, .union 97 15), (11, .union 97 39),
  (6, .union 97 43), (33, .union 97 45), (32, .union 97 71), (193, .union 104 97), (222, .union 139 97),
  (249, .union 141 97), (362, .union 142 97), (29, .union 161 97), (145, .union 162 7), (65, .union 162 11),
  (80, .union 162 14), (114, .union 162 15), (147, .union 162 46), (104, .union 162 75), (169, .union 162 78),
  (729, .union 162 97), (226, .union 162 135), (7, .union 164 13), (131, .union 164 97), (5, .union 165 162),
  (119, .union 166 97), (316, .union 167 97), (135, .union 168 97), (1, .union 169 162), (114, .union 170 97),
  (141, .union 172 97), (184, .union 174 97), (46, .union 193 97), (155, .union 196 97), (18, .union 197 97),
  (152, .union 200 97), (22, .union 201 97), (69, .union 206 162), (254, .union 263 97), (176, .union 267 97),
  (189, .union 269 97), (342, .union 270 97), (9, .union 270 197), (19, .union 271 97), (51, .union 289 97),
  (139, .union 290 97), (6, .union 291 97), (160, .union 292 97), (2, .union 293 97), (80, .union 294 97),
  (95, .union 296 97), (28, .union 297 97), (61, .union 298 97), (74, .union 300 267), (1, .union 301 162),
  (140, .union 302 97), (68, .union 321 97), (156, .union 322 97), (2, .union 323 97), (54, .union 324 97),
  (23, .union 324 296), (82, .union 324 300), (54, .union 325 97), (60, .union 326 97), (42, .union 326 269),
  (66, .union 326 294), (174, .union 328 97), (164, .union 330 97), (173, .union 332 97), (21, .union 361 143),
  (159, .union 385 97), (307, .union 386 97), (70, .union 387 97), (14, .union 387 324), (328, .union 388 97),
  (75, .union 389 97), (69, .union 389 198), (345, .union 390 97), (17, .union 390 332), (203, .union 391 97),
  (324, .union 392 97), (84, .union 393 97), (39, .union 393 296), (358, .union 394 97), (111, .union 395 97),
  (121, .union 395 162), (354, .union 396 97), (30, .union 396 293), (156, .union 397 97), (103, .union 397 174),
  (403, .union 398 97), (164, .union 399 97), (74, .union 399 162), (135, .union 416 97), (65, .union 418 97),
  (49, .union 418 387), (131, .union 420 204), (59, .union 422 385), (46, .union 422 389), (63, .union 426 97),
  (82, .union 430 97), (17, .union 449 97), (50, .union 452 393), (48, .union 452 424), (132, .union 454 271),
  (30, .union 456 270), (12, .union 456 393), (27, .union 456 428), (23, .union 458 97), (89, .union 458 387),
  (15, .union 458 424), (159, .union 460 162), (161, .union 462 162), (164, .union 1537 97), (59, .union 1537 450),
  (311, .union 1538 97), (121, .union 1539 97), (4, .union 1539 324), (77, .union 1539 450), (85, .union 1540 97),
  (46, .union 1540 298), (49, .union 1540 334), (152, .union 1540 448), (117, .union 1541 334), (73, .union 1541 424),
  (64, .union 1541 452), (296, .union 1542 97), (72, .union 1542 198), (186, .union 1543 97), (35, .union 1543 298),
  (5, .union 1543 300), (183, .union 1544 97), (136, .union 1544 202), (9, .union 1544 420), (217, .union 1545 97),
  (9, .union 1545 270), (363, .union 1546 97), (126, .union 1547 97), (390, .union 1548 97), (271, .union 1549 162),
  (410, .union 1550 97), (249, .union 1551 97), (7, .union 1551 162), (139, .union 1568 97), (6, .union 1569 162),
  (6, .union 1570 391), (112, .union 1570 1547), (146, .union 1572 97), (95, .union 1576 194), (107, .union 1578 162),
  (16, .union 1580 174), (91, .union 1582 227), (28, .union 1601 162), (141, .union 1602 162), (163, .union 1604 97),
  (56, .union 1606 97), (28, .union 1608 391), (55, .union 1610 97), (111, .union 1612 97), (37, .union 1612 426),
  (122, .union 1614 162), (307, .union 1664 97), (134, .union 1665 97), (9, .union 1665 194), (78, .union 1665 1610),
  (335, .union 1666 97), (57, .union 1667 97), (147, .union 1667 162), (362, .union 1668 97), (180, .union 1669 97),
  (57, .union 1669 1608), (376, .union 1670 97), (206, .union 1671 97), (358, .union 1672 97), (32, .union 1673 204),
  (106, .union 1673 428), (89, .union 1673 1600), (5, .union 1673 1604), (371, .union 1674 97), (199, .union 1675 97),
  (332, .union 1676 97), (25, .union 1676 1539), (46, .union 1676 1576), (238, .union 1677 97), (402, .union 1678 97),
  (201, .union 1679 97), (15, .union 1679 162), (25, .union 1696 389), (58, .union 1696 393), (31, .union 1696 1608),
  (73, .union 1698 97), (38, .union 1700 206), (67, .union 1700 1600), (50, .union 1702 97), (100, .union 1704 97),
  (151, .union 1706 97), (129, .union 1708 227), (28, .union 1710 97), (136, .union 1728 162), (99, .union 1730 97),
  (6, .union 1732 97), (120, .union 1732 271), (5, .union 1732 397), (1, .union 1732 1570), (81, .union 1734 97),
  (72, .union 1734 162), (97, .union 1736 97), (30, .union 1736 174), (270, .union 1738 162), (100, .union 1740 97),
  (48, .union 1742 162), (329, .union 1792 97), (30, .union 1793 194), (112, .union 1793 1574), (363, .union 1794 97),
  (183, .union 1795 97), (48, .union 1795 1608), (390, .union 1796 97), (26, .union 1797 206), (8, .union 1797 300),
  (124, .union 1797 1580), (410, .union 1798 97), (246, .union 1799 97), (385, .union 1800 97), (265, .union 1801 162),
  (231, .union 1802 97), (174, .union 1802 162), (239, .union 1803 97), (437, .union 1804 97), (181, .union 1805 97),
  (83, .union 1805 1606), (14, .union 1805 1740), (442, .union 1806 97), (247, .union 1807 97), (18, .union 1824 1543),
  (23, .union 1824 1545), (19, .union 1824 1612), (7, .union 1824 1795), (74, .union 1824 1797), (106, .union 1826 1793),
  (139, .union 1828 162), (5, .union 1830 97), (45, .union 1830 269), (39, .union 1830 1797), (124, .union 1832 97),
  (10, .union 1832 162), (84, .union 1834 97), (34, .union 1836 389), (89, .union 1836 456), (104, .union 1838 97),
  (73, .union 1856 97), (90, .union 1856 162), (23, .union 1858 162), (110, .union 1858 227), (112, .union 1860 97),
  (54, .union 1860 162), (121, .union 1862 162), (160, .union 1864 162), (115, .union 1866 97), (154, .union 1868 162),
  (144, .union 1870 162), (357, .union 1920 97), (8, .union 1921 97), (223, .union 1921 162), (370, .union 1922 97),
  (199, .union 1923 97), (341, .union 1924 97), (62, .union 1924 227), (237, .union 1925 97), (402, .union 1926 97),
  (191, .union 1927 97), (266, .union 1928 97), (131, .union 1928 162), (231, .union 1929 97), (395, .union 1930 97),
  (146, .union 1931 97), (37, .union 1931 162), (434, .union 1932 97), (228, .union 1933 97), (55, .union 1934 77),
  (1, .union 1934 79), (217, .union 1934 143), (37, .union 1934 162), (25, .union 1934 323), (50, .union 1934 329),
  (27, .union 1934 333), (5, .union 1934 449), (383, .union 1935 162), (99, .union 1952 97), (43, .union 1954 97),
  (82, .union 1956 97), (150, .union 1958 97), (75, .union 1960 97), (319, .union 1962 97), (58, .union 1964 97),
  (91, .union 1984 97), (35, .union 1984 162), (75, .union 1986 162), (12, .union 1988 97), (253, .union 1988 162),
  (48, .union 1990 97), (107, .union 1992 97), (40, .union 1994 162), (85, .union 1996 97), (1100, .known 2047),
  (629, .known 2046), (894, .known 2045), (957, .known 2043), (947, .known 2039), (1000, .known 2031),
  (34, .fixed 35 false), (55, .fixed 37 false), (143, .fixed 38 false), (51, .fixed 41 false), (140, .fixed 42 false),
  (160, .fixed 44 false), (51, .fixed 67 false), (72, .fixed 69 false), (160, .fixed 70 false), (68, .fixed 73 false),
  (157, .fixed 74 false), (177, .fixed 76 false), (202, .fixed 131 false), (222, .fixed 133 false), (311, .fixed 134 false),
  (219, .fixed 137 false), (307, .fixed 138 false), (328, .fixed 140 false), (223, .fixed 259 false), (244, .fixed 261 false),
  (332, .fixed 262 false), (240, .fixed 265 false), (329, .fixed 266 false), (350, .fixed 268 false), (29157, .fixed 97 true),
  (6171, .fixed 162 true)]

def fiveTree24Node21 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix21 :=
  .leaf fiveTree24Combo21 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix21
    fiveTree24Combo21 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node21

end UnionClosedBoundary.FiniteMask
