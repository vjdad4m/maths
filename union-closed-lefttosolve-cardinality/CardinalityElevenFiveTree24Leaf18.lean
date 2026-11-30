import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo18 : ShapeLPCombo 11 := [
  (16, .score 0), (15, .score 1), (16, .score 2), (5, .score 3), (11, .score 5),
  (12, .score 6), (10, .score 7), (5, .score 8), (10, .score 9), (36, .union 43 7),
  (60, .union 46 7), (54, .union 77 7), (52, .union 78 7), (19, .union 78 46), (18, .union 99 7),
  (7, .union 101 7), (23, .union 102 7), (76, .union 105 7), (92, .union 106 7), (25, .union 106 14),
  (106, .union 108 7), (83, .union 139 7), (37, .union 163 7), (26, .union 165 7), (42, .union 166 7),
  (120, .union 169 7), (14, .union 170 7), (86, .union 170 14), (113, .union 172 7), (29, .union 195 7),
  (18, .union 197 7), (34, .union 198 7), (111, .union 201 7), (128, .union 202 7), (20, .union 204 7),
  (353, .union 224 7), (67, .union 224 174), (163, .union 232 7), (7, .union 233 7), (27, .union 234 7),
  (14, .union 236 7), (31, .union 263 224), (125, .union 267 224), (33, .union 269 7), (81, .union 269 224),
  (131, .union 270 224), (77, .union 291 7), (67, .union 293 224), (83, .union 294 224), (57, .union 297 226),
  (177, .union 298 224), (23, .union 299 224), (158, .union 300 7), (10, .union 301 224), (30, .union 302 7),
  (69, .union 323 224), (27, .union 325 7), (32, .union 325 224), (75, .union 326 7), (152, .union 329 224),
  (168, .union 330 7), (12, .union 332 7), (146, .union 332 224), (20, .union 334 7), (208, .union 352 7),
  (61, .union 353 7), (44, .union 354 353), (110, .union 356 224), (204, .union 360 7), (56, .union 361 7),
  (76, .union 362 7), (63, .union 364 7), (88, .union 387 224), (78, .union 389 7), (94, .union 390 224),
  (148, .union 393 7), (23, .union 393 226), (131, .union 394 224), (57, .union 394 228), (1, .union 396 201),
  (97, .union 396 224), (77, .union 396 354), (24, .union 397 7), (223, .union 416 7), (48, .union 417 204),
  (13, .union 417 228), (18, .union 418 7), (122, .union 418 224), (65, .union 420 224), (64, .union 420 225),
  (223, .union 424 7), (80, .union 425 7), (64, .union 426 7), (132, .union 448 13), (87, .union 449 428),
  (132, .union 450 7), (121, .union 452 7), (215, .union 456 7), (70, .union 457 7), (20, .union 458 7),
  (2, .union 458 396), (63, .union 458 417), (5, .union 458 449), (77, .union 460 7), (167, .union 480 7),
  (154, .union 482 7), (108, .union 484 7), (133, .union 488 7), (86, .union 489 7), (221, .union 490 7),
  (31, .union 490 14), (13, .union 490 331), (182, .union 492 7), (193, .union 496 7), (5, .union 497 7),
  (28, .union 498 7), (13, .union 500 7), (148, .union 504 7), (211, .union 1537 7), (181, .union 1538 7),
  (43, .union 1538 224), (125, .union 1539 224), (131, .union 1540 224), (84, .union 1540 448), (114, .union 1541 224),
  (131, .union 1542 224), (359, .union 1543 224), (288, .union 1544 224), (42, .union 1545 7), (166, .union 1545 224),
  (3, .union 1548 141), (36, .union 1548 426), (81, .union 1548 1547), (68, .union 1549 1546), (61, .union 1550 11),
  (134, .union 1551 224), (188, .union 1568 7), (45, .union 1568 11), (7, .union 1569 1546), (29, .union 1569 1548),
  (18, .union 1570 1548), (27, .union 1572 1550), (8, .union 1573 300), (250, .union 1576 7), (4, .union 1576 481),
  (56, .union 1578 7), (200, .union 1600 7), (9, .union 1600 141), (12, .union 1600 172), (23, .union 1600 1571),
  (48, .union 1601 1546), (53, .union 1602 141), (17, .union 1602 142), (42, .union 1602 1572), (89, .union 1604 1578),
  (20, .union 1606 1546), (248, .union 1608 7), (3, .union 1608 1569), (17, .union 1609 1546), (72, .union 1610 7),
  (30, .union 1610 1574), (116, .union 1612 1570), (6, .union 1612 1576), (204, .union 1632 7), (56, .union 1633 7),
  (76, .union 1634 7), (63, .union 1636 7), (178, .union 1640 7), (10, .union 1642 7), (172, .union 1664 7),
  (3, .union 1664 13), (44, .union 1664 398), (13, .union 1664 1603), (37, .union 1665 11), (46, .union 1665 1548),
  (43, .union 1665 1570), (45, .union 1665 1604), (97, .union 1666 1572), (85, .union 1666 1601), (18, .union 1667 1568),
  (19, .union 1667 1601), (121, .union 1668 1569), (56, .union 1668 1602), (24, .union 1669 1604), (44, .union 1670 224),
  (131, .union 1672 7), (140, .union 1672 224), (138, .union 1673 7), (19, .union 1674 7), (139, .union 1674 224),
  (145, .union 1676 224), (223, .union 1696 7), (14, .union 1697 7), (66, .union 1697 224), (73, .union 1698 7),
  (27, .union 1698 15), (58, .union 1700 7), (29, .union 1700 224), (201, .union 1704 7), (14, .union 1705 7),
  (38, .union 1706 7), (22, .union 1708 7), (188, .union 1728 7), (70, .union 1729 7), (90, .union 1730 7),
  (34, .union 1732 7), (42, .union 1732 224), (191, .union 1736 7), (2, .union 1737 7), (26, .union 1738 231),
  (10, .union 1740 7), (131, .union 1760 7), (2, .union 1760 1573), (132, .union 1764 7), (8, .union 1764 1609),
  (5, .union 1764 1666), (505, .union 1768 7), (38, .union 1792 43), (22, .union 1792 45), (65, .union 1792 75),
  (2, .union 1792 139), (8, .union 1792 141), (73, .union 1792 142), (36, .union 1792 170), (49, .union 1792 204),
  (41, .union 1793 45), (37, .union 1793 395), (132, .union 1793 1580), (3, .union 1793 1610), (113, .union 1794 7),
  (60, .union 1794 484), (55, .union 1794 1609), (24, .union 1795 105), (35, .union 1795 1609), (27, .union 1795 1728),
  (64, .union 1796 297), (125, .union 1796 1577), (29, .union 1796 1610), (40, .union 1797 297), (8, .union 1797 481),
  (26, .union 1797 484), (3, .union 1798 492), (221, .union 1800 7), (91, .union 1800 1798), (188, .union 1801 224),
  (208, .union 1802 224), (22, .union 1803 1664), (195, .union 1804 224), (6, .union 1805 1664), (121, .union 1806 224),
  (25, .union 1824 7), (238, .union 1824 224), (12, .union 1825 7), (117, .union 1825 224), (150, .union 1826 7),
  (112, .union 1828 7), (24, .union 1828 224), (251, .union 1832 7), (73, .union 1833 7), (97, .union 1834 7),
  (19, .union 1836 7), (62, .union 1836 224), (269, .union 1837 224), (55, .union 1856 7), (200, .union 1856 224),
  (119, .union 1857 7), (139, .union 1858 7), (126, .union 1860 224), (241, .union 1864 7), (61, .union 1865 7),
  (85, .union 1866 7), (69, .union 1868 7), (183, .union 1888 7), (16, .union 1890 7), (136, .union 1896 7),
  (275, .union 1920 224), (101, .union 1921 7), (42, .union 1921 224), (31, .union 1922 7), (132, .union 1922 224),
  (150, .union 1924 7), (264, .union 1928 7), (89, .union 1929 224), (71, .union 1930 7), (42, .union 1930 224),
  (84, .union 1932 7), (13, .union 1932 224), (206, .union 1952 7), (20, .union 1953 7), (44, .union 1954 7),
  (28, .union 1956 7), (164, .union 1960 7), (196, .union 1984 7), (8, .union 1985 7), (32, .union 1986 7),
  (100, .union 1988 7), (152, .union 1992 7), (796, .union 2016 7), (6, .union 2024 14), (24, .union 2032 449),
  (64, .union 2032 1546), (1100, .known 2047), (654, .known 2046), (692, .known 2045), (667, .known 2043),
  (885, .known 2039), (1000, .known 2031), (106, .fixed 35 false), (98, .fixed 37 false), (111, .fixed 38 false),
  (171, .fixed 41 false), (184, .fixed 42 false), (175, .fixed 44 false), (100, .fixed 67 false), (92, .fixed 69 false),
  (104, .fixed 70 false), (164, .fixed 73 false), (177, .fixed 74 false), (169, .fixed 76 false), (115, .fixed 131 false),
  (107, .fixed 133 false), (119, .fixed 134 false), (180, .fixed 137 false), (192, .fixed 138 false), (184, .fixed 140 false),
  (147, .fixed 259 false), (138, .fixed 261 false), (151, .fixed 262 false), (211, .fixed 265 false), (224, .fixed 266 false),
  (215, .fixed 268 false), (128, .fixed 97 false), (140, .fixed 98 false), (132, .fixed 100 false), (205, .fixed 104 false),
  (143, .fixed 161 false), (155, .fixed 162 false), (147, .fixed 164 false), (220, .fixed 168 false), (136, .fixed 193 false),
  (149, .fixed 194 false), (140, .fixed 196 false), (213, .fixed 200 false), (174, .fixed 289 false), (187, .fixed 290 false),
  (178, .fixed 292 false), (251, .fixed 296 false), (168, .fixed 321 false), (180, .fixed 322 false), (172, .fixed 324 false),
  (245, .fixed 328 false), (183, .fixed 385 false), (195, .fixed 386 false), (187, .fixed 388 false), (260, .fixed 392 false),
  (15104, .fixed 7 true), (6515, .fixed 224 true)]

def fiveTree24Node18 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix18 :=
  .leaf fiveTree24Combo18 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix18
    fiveTree24Combo18 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node18

end UnionClosedBoundary.FiniteMask
