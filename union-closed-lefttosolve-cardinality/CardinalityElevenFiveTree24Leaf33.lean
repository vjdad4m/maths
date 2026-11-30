import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo33 : ShapeLPCombo 11 := [
  (27, .score 0), (15, .score 1), (3, .score 2), (3, .score 3), (29, .score 5),
  (10, .score 6), (3, .score 7), (3, .score 8), (7, .score 9), (83, .union 35 7),
  (172, .union 35 13), (69, .union 38 35), (69, .union 42 35), (66, .union 44 35), (12, .union 46 35),
  (6, .union 71 35), (6, .union 75 35), (180, .union 76 35), (32, .union 78 77), (83, .union 97 11),
  (236, .union 97 14), (13, .union 97 15), (876, .union 97 35), (69, .union 97 44), (117, .union 97 76),
  (109, .union 100 35), (109, .union 104 35), (54, .union 108 78), (83, .union 131 35), (69, .union 135 35),
  (69, .union 139 35), (52, .union 140 35), (34, .union 140 67), (249, .union 140 99), (182, .union 141 97),
  (286, .union 142 35), (69, .union 162 35), (130, .union 164 35), (28, .union 164 97), (51, .union 166 35),
  (158, .union 168 97), (51, .union 170 35), (82, .union 172 97), (15, .union 174 78), (123, .union 193 35),
  (3, .union 194 15), (203, .union 194 35), (297, .union 196 35), (121, .union 197 35), (297, .union 200 35),
  (132, .union 202 35), (99, .union 204 35), (108, .union 205 35), (11, .union 206 46), (44, .union 206 143),
  (12, .union 228 35), (86, .union 236 35), (78, .union 259 35), (62, .union 263 35), (62, .union 267 35),
  (340, .union 268 35), (52, .union 269 202), (36, .union 289 35), (64, .union 290 35), (150, .union 292 35),
  (45, .union 294 35), (153, .union 296 35), (42, .union 298 35), (7, .union 302 35), (92, .union 321 35),
  (137, .union 322 35), (277, .union 324 35), (22, .union 325 35), (139, .union 326 35), (261, .union 328 35),
  (30, .union 328 201), (90, .union 329 270), (176, .union 330 35), (319, .union 332 35), (232, .union 334 35),
  (105, .union 352 35), (15, .union 356 270), (20, .union 356 321), (61, .union 356 322), (7, .union 360 174),
  (53, .union 360 269), (37, .union 360 330), (58, .union 385 35), (109, .union 385 224), (10, .union 386 35),
  (90, .union 386 201), (62, .union 387 204), (340, .union 388 35), (93, .union 389 325), (84, .union 389 326),
  (7, .union 390 35), (8, .union 390 44), (6, .union 390 195), (91, .union 390 228), (23, .union 390 232),
  (3, .union 390 298), (334, .union 392 35), (15, .union 393 44), (3, .union 393 292), (159, .union 393 300),
  (37, .union 394 232), (400, .union 396 35), (44, .union 397 35), (309, .union 398 97), (145, .union 416 35),
  (7, .union 416 321), (1, .union 416 356), (45, .union 418 35), (19, .union 420 198), (13, .union 424 35),
  (15, .union 426 390), (4, .union 428 35), (292, .union 448 35), (69, .union 449 35), (36, .union 450 271),
  (6, .union 450 422), (151, .union 450 428), (337, .union 452 35), (193, .union 453 97), (215, .union 454 35),
  (319, .union 456 35), (18, .union 456 329), (148, .union 457 97), (232, .union 458 35), (11, .union 460 35),
  (361, .union 460 97), (75, .union 461 35), (232, .union 462 35), (77, .union 480 35), (79, .union 484 97),
  (78, .union 488 386), (50, .union 492 35), (107, .union 496 35), (84, .union 500 35), (84, .union 504 35),
  (50, .union 508 35), (158, .union 1537 35), (21, .union 1538 35), (9, .union 1538 269), (5, .union 1538 332),
  (100, .union 1538 333), (54, .union 1538 424), (45, .union 1538 449), (5, .union 1539 390), (46, .union 1539 424),
  (311, .union 1540 35), (20, .union 1540 480), (68, .union 1541 270), (73, .union 1541 386), (14, .union 1541 394),
  (9, .union 1541 422), (54, .union 1542 35), (38, .union 1542 198), (43, .union 1542 232), (119, .union 1542 397),
  (18, .union 1542 454), (18, .union 1543 15), (4, .union 1543 322), (331, .union 1544 35), (34, .union 1545 35),
  (131, .union 1545 204), (273, .union 1546 97), (22, .union 1547 78), (168, .union 1548 35), (220, .union 1548 97),
  (161, .union 1549 97), (224, .union 1550 35), (70, .union 1550 97), (94, .union 1568 35), (1, .union 1568 194),
  (36, .union 1568 391), (33, .union 1570 78), (118, .union 1572 97), (29, .union 1572 99), (147, .union 1576 99),
  (77, .union 1580 35), (63, .union 1580 269), (282, .union 1600 35), (102, .union 1601 35), (71, .union 1602 35),
  (88, .union 1602 77), (51, .union 1602 172), (1, .union 1602 395), (325, .union 1604 35), (85, .union 1605 97),
  (218, .union 1606 35), (290, .union 1608 97), (35, .union 1608 395), (85, .union 1609 35), (3, .union 1610 35),
  (20, .union 1610 98), (49, .union 1610 108), (33, .union 1610 172), (112, .union 1610 206), (357, .union 1612 35),
  (58, .union 1613 35), (214, .union 1614 35), (73, .union 1632 78), (10, .union 1632 140), (1, .union 1632 141),
  (64, .union 1636 97), (64, .union 1640 35), (2, .union 1644 420), (30, .union 1644 450), (331, .union 1664 35),
  (165, .union 1665 97), (13, .union 1666 35), (261, .union 1666 97), (22, .union 1667 35), (6, .union 1668 35),
  (381, .union 1668 97), (161, .union 1669 35), (268, .union 1670 35), (26, .union 1670 424), (355, .union 1672 35),
  (27, .union 1672 46), (6, .union 1672 392), (35, .union 1673 15), (15, .union 1673 324), (10, .union 1673 330),
  (13, .union 1673 332), (77, .union 1673 394), (12, .union 1673 1568), (113, .union 1674 35), (51, .union 1674 204),
  (78, .union 1674 364), (51, .union 1674 420), (434, .union 1676 35), (148, .union 1677 35), (304, .union 1678 97),
  (95, .union 1696 390), (52, .union 1696 394), (32, .union 1700 35), (95, .union 1700 270), (12, .union 1700 390),
  (10, .union 1704 198), (74, .union 1704 206), (122, .union 1708 97), (200, .union 1728 35), (125, .union 1728 97),
  (85, .union 1729 35), (26, .union 1730 35), (104, .union 1730 394), (87, .union 1730 420), (357, .union 1732 35),
  (58, .union 1733 35), (252, .union 1734 35), (357, .union 1736 35), (58, .union 1737 35), (214, .union 1738 35),
  (20, .union 1740 35), (360, .union 1740 97), (150, .union 1741 35), (363, .union 1742 35), (20, .union 1760 14),
  (17, .union 1760 270), (6, .union 1760 329), (20, .union 1760 424), (32, .union 1764 35), (32, .union 1768 35),
  (83, .union 1792 35), (243, .union 1792 97), (159, .union 1793 35), (267, .union 1794 97), (14, .union 1795 97),
  (38, .union 1796 35), (343, .union 1796 97), (154, .union 1797 35), (286, .union 1798 35), (381, .union 1800 35),
  (154, .union 1801 97), (97, .union 1802 35), (190, .union 1802 97), (159, .union 1804 35), (267, .union 1804 97),
  (139, .union 1805 35), (295, .union 1806 35), (132, .union 1824 35), (1, .union 1824 46), (8, .union 1824 1538),
  (132, .union 1828 99), (132, .union 1832 97), (113, .union 1836 97), (298, .union 1856 35), (8, .union 1856 302),
  (13, .union 1856 397), (21, .union 1857 390), (57, .union 1857 1704), (3, .union 1858 35), (162, .union 1858 198),
  (45, .union 1858 202), (325, .union 1860 35), (25, .union 1860 97), (49, .union 1861 35), (205, .union 1862 35),
  (316, .union 1864 35), (34, .union 1864 97), (49, .union 1865 97), (205, .union 1866 35), (371, .union 1868 35),
  (9, .union 1869 35), (195, .union 1870 35), (56, .union 1888 97), (23, .union 1892 97), (23, .union 1896 97),
  (60, .union 1920 35), (322, .union 1920 97), (70, .union 1921 97), (84, .union 1921 99), (286, .union 1922 35),
  (426, .union 1924 97), (139, .union 1925 35), (295, .union 1926 35), (432, .union 1928 97), (139, .union 1929 35),
  (295, .union 1930 35), (425, .union 1932 35), (36, .union 1932 97), (108, .union 1933 97), (5, .union 1933 142),
  (294, .union 1934 35), (132, .union 1952 35), (113, .union 1956 35), (113, .union 1960 35), (84, .union 1964 97),
  (350, .union 1984 35), (49, .union 1985 35), (205, .union 1986 35), (371, .union 1988 35), (9, .union 1989 35),
  (370, .union 1990 35), (371, .union 1992 35), (9, .union 1993 35), (338, .union 1994 35), (381, .union 1996 97),
  (23, .union 2016 35), (19, .union 2032 35), (1100, .known 2047), (425, .known 2046), (678, .known 2045),
  (945, .known 2043), (945, .known 2039), (1000, .known 2031), (26274, .fixed 35 true), (123, .fixed 69 false),
  (208, .fixed 70 false), (123, .fixed 73 false), (208, .fixed 74 false), (172, .fixed 133 false), (256, .fixed 134 false),
  (172, .fixed 137 false), (256, .fixed 138 false), (167, .fixed 261 false), (251, .fixed 262 false), (167, .fixed 265 false),
  (251, .fixed 266 false), (9789, .fixed 97 true)]

def fiveTree24Node33 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix33 :=
  .leaf fiveTree24Combo33 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix33
    fiveTree24Combo33 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node33

end UnionClosedBoundary.FiniteMask
