import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo29 : ShapeLPCombo 11 := [
  (18, .score 0), (18, .score 1), (8, .score 2), (8, .score 3), (19, .score 5),
  (9, .score 6), (3, .score 7), (7, .score 8), (10, .score 9), (71, .union 35 7),
  (71, .union 35 11), (163, .union 35 13), (21, .union 44 35), (78, .union 67 35), (22, .union 71 35),
  (22, .union 75 35), (18, .union 76 7), (18, .union 76 11), (29, .union 76 15), (1075, .union 76 35),
  (25, .union 76 45), (25, .union 76 46), (5, .union 76 67), (16, .union 78 44), (153, .union 100 35),
  (17, .union 101 35), (17, .union 102 76), (153, .union 104 35), (17, .union 105 35), (17, .union 106 76),
  (27, .union 131 35), (56, .union 131 76), (73, .union 139 76), (263, .union 140 35), (7, .union 140 131),
  (146, .union 141 111), (168, .union 142 111), (13, .union 164 14), (130, .union 164 35), (68, .union 165 76),
  (68, .union 166 76), (130, .union 168 35), (68, .union 169 76), (68, .union 170 76), (27, .union 172 111),
  (13, .union 172 141), (66, .union 195 35), (118, .union 197 35), (118, .union 201 35), (100, .union 205 35),
  (73, .union 224 35), (156, .union 228 35), (156, .union 232 35), (65, .union 259 35), (35, .union 263 35),
  (35, .union 267 35), (189, .union 268 35), (27, .union 268 259), (130, .union 269 35), (33, .union 270 226),
  (163, .union 292 35), (30, .union 293 35), (2, .union 294 35), (28, .union 294 204), (53, .union 295 76),
  (163, .union 296 35), (30, .union 297 35), (30, .union 298 35), (81, .union 299 76), (20, .union 300 202),
  (27, .union 323 204), (89, .union 325 35), (123, .union 326 35), (123, .union 329 35), (123, .union 330 35),
  (218, .union 332 35), (53, .union 333 35), (53, .union 334 35), (157, .union 352 35), (22, .union 353 35),
  (6, .union 354 35), (16, .union 354 224), (118, .union 356 35), (84, .union 360 35), (33, .union 360 202),
  (47, .union 364 35), (10, .union 387 204), (19, .union 389 206), (87, .union 390 35), (1, .union 390 389),
  (87, .union 393 35), (87, .union 393 202), (96, .union 394 224), (28, .union 394 325), (252, .union 396 35),
  (16, .union 396 225), (63, .union 397 35), (116, .union 398 76), (123, .union 416 35), (74, .union 417 204),
  (74, .union 418 204), (169, .union 420 35), (169, .union 424 35), (118, .union 426 76), (104, .union 428 35),
  (266, .union 448 35), (17, .union 449 206), (40, .union 450 389), (262, .union 452 35), (64, .union 453 35),
  (43, .union 453 76), (107, .union 454 35), (262, .union 456 35), (107, .union 457 76), (70, .union 458 35),
  (35, .union 458 449), (223, .union 460 35), (165, .union 461 35), (131, .union 462 35), (101, .union 484 111),
  (101, .union 488 35), (9, .union 492 35), (186, .union 496 35), (110, .union 500 35), (110, .union 504 35),
  (2, .union 508 35), (118, .union 1537 44), (83, .union 1537 450), (33, .union 1538 35), (43, .union 1538 197),
  (51, .union 1538 300), (74, .union 1538 416), (24, .union 1539 268), (256, .union 1540 35), (16, .union 1540 225),
  (1, .union 1540 354), (3, .union 1540 448), (21, .union 1541 202), (54, .union 1541 300), (66, .union 1541 480),
  (4, .union 1542 44), (39, .union 1542 198), (57, .union 1542 387), (50, .union 1542 394), (24, .union 1542 450),
  (256, .union 1544 35), (19, .union 1544 450), (75, .union 1545 14), (98, .union 1545 198), (24, .union 1546 168),
  (269, .union 1548 35), (30, .union 1549 76), (50, .union 1549 164), (36, .union 1549 1546), (116, .union 1550 35),
  (90, .union 1568 35), (74, .union 1569 76), (74, .union 1570 76), (114, .union 1572 1546), (199, .union 1573 76),
  (34, .union 1580 35), (266, .union 1600 35), (166, .union 1601 76), (49, .union 1602 76), (117, .union 1602 77),
  (262, .union 1604 35), (107, .union 1605 76), (107, .union 1606 35), (262, .union 1608 35), (69, .union 1609 35),
  (21, .union 1609 76), (107, .union 1610 1568), (223, .union 1612 35), (340, .union 1613 35), (65, .union 1614 35),
  (101, .union 1632 78), (9, .union 1632 141), (39, .union 1632 168), (63, .union 1636 35), (37, .union 1636 76),
  (101, .union 1640 35), (192, .union 1664 35), (117, .union 1664 76), (218, .union 1665 76), (218, .union 1666 76),
  (53, .union 1667 76), (127, .union 1668 35), (185, .union 1668 76), (123, .union 1669 35), (46, .union 1669 1644),
  (75, .union 1670 389), (47, .union 1670 1576), (311, .union 1672 35), (2, .union 1672 458), (35, .union 1673 35),
  (24, .union 1673 198), (76, .union 1673 480), (35, .union 1673 1572), (3, .union 1674 224), (86, .union 1674 390),
  (42, .union 1674 449), (286, .union 1676 35), (90, .union 1677 35), (90, .union 1678 35), (43, .union 1696 201),
  (97, .union 1696 270), (73, .union 1696 449), (18, .union 1697 204), (29, .union 1697 225), (96, .union 1700 35),
  (20, .union 1700 480), (47, .union 1700 1670), (74, .union 1704 14), (25, .union 1704 204), (64, .union 1704 206),
  (66, .union 1708 35), (16, .union 1708 76), (305, .union 1728 76), (160, .union 1729 35), (44, .union 1730 35),
  (52, .union 1730 397), (17, .union 1730 1609), (47, .union 1730 1698), (276, .union 1732 35), (79, .union 1733 35),
  (118, .union 1734 35), (276, .union 1736 35), (79, .union 1737 35), (79, .union 1738 35), (763, .union 1740 35),
  (6, .union 1740 428), (54, .union 1740 1539), (22, .union 1741 108), (124, .union 1741 172), (39, .union 1741 1674),
  (90, .union 1742 108), (94, .union 1742 236), (154, .union 1760 35), (72, .union 1764 35), (111, .union 1768 35),
  (268, .union 1792 35), (11, .union 1792 131), (104, .union 1793 35), (75, .union 1793 1580), (179, .union 1794 76),
  (6, .union 1795 76), (274, .union 1796 35), (122, .union 1797 1576), (122, .union 1798 35), (274, .union 1800 35),
  (122, .union 1801 35), (122, .union 1802 111), (239, .union 1804 35), (34, .union 1805 35), (304, .union 1806 35),
  (174, .union 1824 111), (124, .union 1827 76), (14, .union 1828 35), (103, .union 1828 76), (14, .union 1832 35),
  (103, .union 1832 76), (27, .union 1836 35), (267, .union 1856 35), (16, .union 1857 35), (97, .union 1857 76),
  (113, .union 1858 35), (230, .union 1860 35), (24, .union 1861 35), (24, .union 1862 35), (230, .union 1864 35),
  (24, .union 1865 35), (24, .union 1866 35), (161, .union 1868 35), (82, .union 1870 35), (27, .union 1888 35),
  (81, .union 1888 76), (17, .union 1892 35), (17, .union 1896 35), (181, .union 1900 35), (318, .union 1920 35),
  (9, .union 1921 35), (167, .union 1921 76), (10, .union 1922 35), (166, .union 1922 76), (280, .union 1924 35),
  (12, .union 1924 1632), (97, .union 1925 35), (54, .union 1926 35), (5, .union 1926 325), (39, .union 1926 389),
  (239, .union 1928 35), (33, .union 1928 1541), (20, .union 1928 1572), (97, .union 1929 35), (94, .union 1930 35),
  (3, .union 1930 1600), (235, .union 1932 35), (21, .union 1933 35), (124, .union 1934 35), (170, .union 1952 76),
  (27, .union 1954 76), (90, .union 1956 35), (90, .union 1960 35), (283, .union 1984 35), (87, .union 1985 35),
  (86, .union 1986 35), (1, .union 1986 76), (227, .union 1988 35), (224, .union 1992 35), (21, .union 1996 131),
  (73, .union 1996 135), (28, .union 1996 226), (12, .union 1996 387), (80, .union 2016 35), (84, .union 2032 35),
  (1100, .known 2047), (614, .known 2046), (614, .known 2045), (837, .known 2043), (837, .known 2039),
  (1000, .known 2031), (20894, .fixed 35 true), (157, .fixed 69 false), (157, .fixed 70 false), (157, .fixed 73 false),
  (157, .fixed 74 false), (197, .fixed 133 false), (197, .fixed 134 false), (197, .fixed 137 false), (197, .fixed 138 false),
  (167, .fixed 261 false), (167, .fixed 262 false), (167, .fixed 265 false), (167, .fixed 266 false), (79, .fixed 97 false),
  (79, .fixed 98 false), (119, .fixed 161 false), (119, .fixed 162 false), (89, .fixed 289 false), (89, .fixed 290 false),
  (191, .fixed 193 false), (191, .fixed 194 false), (161, .fixed 321 false), (161, .fixed 322 false), (201, .fixed 385 false),
  (201, .fixed 386 false), (265, .fixed 196 false), (265, .fixed 200 false), (235, .fixed 324 false), (235, .fixed 328 false),
  (275, .fixed 388 false), (275, .fixed 392 false), (85, .fixed 37 false), (85, .fixed 38 false), (85, .fixed 41 false),
  (85, .fixed 42 false), (5009, .fixed 76 true)]

def fiveTree24Node29 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix29 :=
  .leaf fiveTree24Combo29 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix29
    fiveTree24Combo29 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node29

end UnionClosedBoundary.FiniteMask
