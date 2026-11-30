import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo30 : ShapeLPCombo 11 := [
  (30, .score 0), (12, .score 1), (9, .score 2), (2, .score 3), (33, .score 5),
  (2, .score 6), (2, .score 7), (2, .score 8), (7, .score 9), (92, .union 35 11),
  (116, .union 35 13), (539, .union 37 35), (70, .union 42 35), (94, .union 44 35), (92, .union 67 35),
  (26, .union 71 35), (81, .union 75 35), (185, .union 76 35), (120, .union 76 37), (113, .union 77 37),
  (256, .union 78 35), (94, .union 100 35), (137, .union 104 35), (53, .union 106 35), (41, .union 108 14),
  (191, .union 131 35), (26, .union 135 35), (81, .union 139 35), (229, .union 140 35), (77, .union 140 37),
  (113, .union 141 37), (6, .union 142 15), (213, .union 142 35), (94, .union 164 35), (137, .union 168 35),
  (53, .union 170 35), (41, .union 172 14), (43, .union 172 37), (81, .union 195 35), (113, .union 197 35),
  (270, .union 198 35), (325, .union 202 35), (48, .union 203 142), (356, .union 204 35), (100, .union 205 35),
  (33, .union 206 35), (137, .union 224 35), (53, .union 226 35), (59, .union 228 35), (36, .union 232 35),
  (65, .union 236 35), (92, .union 259 37), (26, .union 263 35), (82, .union 267 35), (73, .union 268 35),
  (233, .union 268 37), (59, .union 269 35), (264, .union 270 35), (6, .union 270 269), (94, .union 292 35),
  (137, .union 296 35), (52, .union 298 35), (44, .union 300 35), (82, .union 323 35), (113, .union 325 37),
  (270, .union 326 35), (168, .union 329 35), (237, .union 330 37), (48, .union 330 269), (41, .union 330 300),
  (62, .union 331 35), (56, .union 332 35), (150, .union 332 37), (9, .union 332 203), (1, .union 332 298),
  (100, .union 333 37), (261, .union 334 35), (137, .union 352 37), (53, .union 354 35), (85, .union 356 35),
  (86, .union 357 35), (131, .union 360 35), (9, .union 362 234), (65, .union 364 37), (82, .union 387 35),
  (86, .union 389 35), (27, .union 389 37), (270, .union 390 35), (159, .union 393 35), (9, .union 393 360),
  (62, .union 394 35), (264, .union 394 37), (14, .union 395 78), (141, .union 396 35), (216, .union 396 37),
  (100, .union 397 37), (149, .union 398 35), (10, .union 398 108), (4, .union 398 395), (137, .union 416 37),
  (136, .union 417 35), (53, .union 418 35), (85, .union 420 35), (140, .union 424 35), (27, .union 426 14),
  (299, .union 448 35), (49, .union 448 37), (148, .union 449 37), (315, .union 450 37), (62, .union 451 35),
  (238, .union 452 35), (118, .union 452 37), (78, .union 453 14), (11, .union 453 450), (16, .union 454 7),
  (25, .union 454 228), (339, .union 456 37), (73, .union 456 39), (70, .union 457 37), (360, .union 458 35),
  (368, .union 460 35), (199, .union 462 35), (105, .union 480 462), (61, .union 484 454), (102, .union 488 35),
  (31, .union 488 334), (36, .union 492 35), (160, .union 496 35), (68, .union 500 35), (148, .union 504 35),
  (34, .union 508 35), (142, .union 1537 35), (125, .union 1538 35), (95, .union 1538 37), (45, .union 1538 201),
  (60, .union 1539 37), (227, .union 1540 35), (27, .union 1540 428), (34, .union 1540 480), (91, .union 1541 35),
  (20, .union 1542 15), (123, .union 1542 201), (78, .union 1542 332), (27, .union 1542 482), (331, .union 1544 35),
  (32, .union 1545 7), (61, .union 1545 35), (52, .union 1545 37), (303, .union 1546 37), (23, .union 1547 206),
  (12, .union 1547 453), (150, .union 1548 35), (184, .union 1548 37), (73, .union 1549 37), (136, .union 1550 35),
  (26, .union 1550 38), (40, .union 1550 398), (30, .union 1568 460), (31, .union 1570 35), (62, .union 1572 1550),
  (106, .union 1576 206), (38, .union 1580 37), (331, .union 1600 35), (61, .union 1601 35), (85, .union 1601 37),
  (290, .union 1602 37), (2, .union 1602 142), (11, .union 1602 1576), (300, .union 1604 35), (34, .union 1604 37),
  (73, .union 1605 37), (33, .union 1606 108), (4, .union 1606 203), (61, .union 1606 457), (77, .union 1606 461),
  (90, .union 1606 1568), (195, .union 1608 35), (195, .union 1608 37), (141, .union 1609 37), (303, .union 1610 35),
  (29, .union 1610 37), (371, .union 1612 35), (45, .union 1613 35), (272, .union 1614 35), (118, .union 1632 37),
  (38, .union 1636 37), (106, .union 1640 37), (4, .union 1644 37), (331, .union 1664 35), (61, .union 1665 35),
  (85, .union 1665 37), (266, .union 1666 37), (37, .union 1666 457), (35, .union 1667 37), (144, .union 1668 35),
  (190, .union 1668 37), (73, .union 1669 37), (142, .union 1670 35), (103, .union 1670 232), (20, .union 1670 449),
  (390, .union 1672 35), (141, .union 1673 39), (108, .union 1674 35), (224, .union 1674 37), (35, .union 1676 35),
  (336, .union 1676 37), (45, .union 1677 35), (272, .union 1678 35), (52, .union 1696 14), (3, .union 1696 39),
  (63, .union 1696 332), (38, .union 1700 428), (106, .union 1704 37), (4, .union 1708 37), (390, .union 1728 35),
  (141, .union 1729 37), (2, .union 1730 35), (330, .union 1730 37), (70, .union 1732 35), (301, .union 1732 37),
  (45, .union 1733 35), (272, .union 1734 35), (136, .union 1736 35), (303, .union 1736 37), (125, .union 1737 35),
  (352, .union 1738 35), (397, .union 1740 35), (8, .union 1741 37), (272, .union 1742 35), (106, .union 1760 35),
  (4, .union 1764 37), (84, .union 1768 37), (142, .union 1792 35), (190, .union 1792 454), (85, .union 1793 206),
  (18, .union 1793 362), (44, .union 1793 395), (215, .union 1794 35), (88, .union 1794 398), (35, .union 1795 35),
  (296, .union 1796 35), (5, .union 1796 484), (35, .union 1796 1603), (29, .union 1797 35), (45, .union 1797 206),
  (265, .union 1798 35), (390, .union 1800 35), (107, .union 1801 35), (34, .union 1801 37), (333, .union 1802 37),
  (1, .union 1803 37), (110, .union 1804 35), (261, .union 1804 37), (46, .union 1805 37), (273, .union 1806 35),
  (118, .union 1824 37), (229, .union 1828 37), (100, .union 1832 37), (6, .union 1832 234), (5, .union 1836 37),
  (197, .union 1856 35), (193, .union 1856 37), (141, .union 1857 37), (301, .union 1858 35), (32, .union 1858 37),
  (1, .union 1859 37), (365, .union 1860 35), (6, .union 1860 234), (46, .union 1861 35), (273, .union 1862 35),
  (384, .union 1864 35), (55, .union 1864 37), (126, .union 1865 35), (352, .union 1866 37), (153, .union 1868 35),
  (244, .union 1868 37), (8, .union 1869 37), (348, .union 1870 35), (106, .union 1888 37), (5, .union 1892 37),
  (85, .union 1896 35), (390, .union 1920 37), (141, .union 1921 35), (333, .union 1922 35), (1, .union 1923 37),
  (316, .union 1924 35), (55, .union 1924 37), (46, .union 1925 35), (273, .union 1926 35), (134, .union 1928 35),
  (305, .union 1928 37), (126, .union 1929 35), (352, .union 1930 35), (234, .union 1932 35), (164, .union 1932 37),
  (8, .union 1933 35), (398, .union 1934 35), (24, .union 1952 35), (77, .union 1952 39), (6, .union 1952 234),
  (5, .union 1956 35), (85, .union 1960 37), (26, .union 1964 35), (50, .union 1984 35), (389, .union 1984 37),
  (126, .union 1985 35), (352, .union 1986 35), (386, .union 1988 35), (12, .union 1988 37), (8, .union 1989 35),
  (460, .union 1990 35), (221, .union 1992 35), (256, .union 1992 37), (100, .union 1993 35), (362, .union 1994 35),
  (414, .union 1996 37), (85, .union 2016 35), (53, .union 2024 35), (90, .union 2032 35), (1100, .known 2047),
  (380, .known 2046), (746, .known 2045), (819, .known 2043), (948, .known 2039), (1000, .known 2031),
  (25842, .fixed 35 true), (116, .fixed 69 false), (238, .fixed 70 false), (159, .fixed 73 false), (281, .fixed 74 false),
  (116, .fixed 133 false), (238, .fixed 134 false), (159, .fixed 137 false), (281, .fixed 138 false), (116, .fixed 261 false),
  (238, .fixed 262 false), (159, .fixed 265 false), (281, .fixed 266 false), (70, .fixed 98 false), (70, .fixed 162 false),
  (70, .fixed 290 false), (159, .fixed 193 false), (281, .fixed 194 false), (159, .fixed 321 false), (281, .fixed 322 false),
  (159, .fixed 385 false), (281, .fixed 386 false), (305, .fixed 196 false), (348, .fixed 200 false), (306, .fixed 324 false),
  (349, .fixed 328 false), (306, .fixed 388 false), (349, .fixed 392 false), (12752, .fixed 37 true)]

def fiveTree24Node30 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix30 :=
  .leaf fiveTree24Combo30 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix30
    fiveTree24Combo30 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node30

end UnionClosedBoundary.FiniteMask
