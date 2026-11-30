import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo15 : ShapeLPCombo 11 := [
  (13, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (9, .score 5),
  (9, .score 6), (8, .score 7), (8, .score 8), (29, .score 9), (2, .union 135 107),
  (87, .union 141 107), (69, .union 327 229), (172, .union 1537 15), (164, .union 1537 39), (162, .union 1537 43),
  (150, .union 1537 45), (213, .union 1537 46), (101, .union 1537 47), (162, .union 1537 71), (160, .union 1537 75),
  (162, .union 1537 77), (211, .union 1537 78), (101, .union 1537 79), (152, .union 1537 99), (154, .union 1537 101),
  (203, .union 1537 102), (91, .union 1537 103), (152, .union 1537 105), (202, .union 1537 106), (203, .union 1537 108),
  (91, .union 1537 109), (151, .union 1537 110), (162, .union 1537 135), (164, .union 1537 139), (215, .union 1537 142),
  (96, .union 1537 143), (156, .union 1537 163), (158, .union 1537 165), (226, .union 1537 166), (96, .union 1537 167),
  (156, .union 1537 169), (206, .union 1537 170), (94, .union 1537 171), (207, .union 1537 172), (96, .union 1537 173),
  (156, .union 1537 174), (154, .union 1537 195), (156, .union 1537 197), (205, .union 1537 198), (93, .union 1537 199),
  (154, .union 1537 201), (203, .union 1537 202), (91, .union 1537 203), (205, .union 1537 204), (93, .union 1537 205),
  (154, .union 1537 206), (44, .union 1537 224), (146, .union 1537 225), (195, .union 1537 226), (197, .union 1537 228),
  (144, .union 1537 230), (195, .union 1537 232), (142, .union 1537 234), (144, .union 1537 236), (167, .union 1537 263),
  (165, .union 1537 267), (167, .union 1537 269), (202, .union 1537 270), (107, .union 1537 271), (158, .union 1537 291),
  (159, .union 1537 293), (209, .union 1537 294), (98, .union 1537 295), (157, .union 1537 297), (207, .union 1537 298),
  (96, .union 1537 299), (208, .union 1537 300), (98, .union 1537 301), (158, .union 1537 302), (155, .union 1537 323),
  (157, .union 1537 325), (206, .union 1537 326), (26, .union 1537 327), (155, .union 1537 329), (205, .union 1537 330),
  (93, .union 1537 331), (206, .union 1537 332), (95, .union 1537 333), (155, .union 1537 334), (188, .union 1537 352),
  (197, .union 1537 354), (198, .union 1537 356), (85, .union 1537 357), (146, .union 1537 358), (197, .union 1537 360),
  (83, .union 1537 361), (144, .union 1537 362), (145, .union 1537 364), (159, .union 1537 387), (161, .union 1537 389),
  (210, .union 1537 390), (100, .union 1537 391), (159, .union 1537 393), (209, .union 1537 394), (98, .union 1537 395),
  (210, .union 1537 396), (100, .union 1537 397), (160, .union 1537 398), (187, .union 1537 416), (85, .union 1537 417),
  (201, .union 1537 418), (88, .union 1537 419), (202, .union 1537 420), (90, .union 1537 421), (151, .union 1537 422),
  (201, .union 1537 424), (88, .union 1537 425), (149, .union 1537 426), (150, .union 1537 428), (220, .union 1537 448),
  (98, .union 1537 449), (199, .union 1537 450), (86, .union 1537 451), (200, .union 1537 452), (87, .union 1537 453),
  (148, .union 1537 454), (198, .union 1537 456), (85, .union 1537 457), (146, .union 1537 458), (148, .union 1537 460),
  (191, .union 1537 480), (76, .union 1537 481), (136, .union 1537 482), (138, .union 1537 484), (136, .union 1537 488),
  (222, .union 1537 496), (152, .union 1537 498), (154, .union 1537 500), (152, .union 1537 504), (30, .union 1538 224),
  (63, .union 1538 353), (35, .union 1538 416), (14, .union 1538 449), (48, .union 1539 353), (38, .union 1540 224),
  (30, .union 1540 352), (37, .union 1540 353), (37, .union 1540 449), (20, .union 1542 417), (80, .union 1544 224),
  (47, .union 1544 417), (25, .union 1545 224), (38, .union 1548 141), (13, .union 1551 355), (2, .union 1569 135),
  (90, .union 1570 1537), (82, .union 1572 1546), (15, .union 1574 1537), (14, .union 1575 229), (4, .union 1578 1537),
  (14, .union 1580 1537), (30, .union 1600 141), (22, .union 1600 1550), (6, .union 1600 1551), (28, .union 1600 1571),
  (87, .union 1602 1537), (1, .union 1603 1568), (89, .union 1604 1537), (23, .union 1605 1568), (12, .union 1606 1537),
  (29, .union 1608 1569), (5, .union 1608 1572), (10, .union 1610 1537), (6, .union 1612 1537), (79, .union 1632 1537),
  (2, .union 1636 1537), (2, .union 1664 1550), (14, .union 1664 1571), (22, .union 1664 1603), (17, .union 1664 1605),
  (2, .union 1664 1612), (14, .union 1665 1548), (46, .union 1666 1548), (45, .union 1666 1576), (16, .union 1668 1546),
  (9, .union 1668 1569), (34, .union 1668 1576), (34, .union 1668 1608), (17, .union 1670 1600), (15, .union 1672 270),
  (50, .union 1672 1541), (27, .union 1672 1542), (15, .union 1674 1568), (17, .union 1676 1537), (70, .union 1696 1537),
  (13, .union 1696 1542), (15, .union 1697 1544), (5, .union 1698 1537), (7, .union 1700 1537), (5, .union 1704 1537),
  (81, .union 1728 1537), (23, .union 1729 1545), (2, .union 1730 1537), (4, .union 1732 1537), (2, .union 1736 1537),
  (7, .union 1792 1568), (4, .union 1792 1572), (10, .union 1792 1576), (38, .union 1792 1601), (18, .union 1792 1608),
  (33, .union 1792 1664), (28, .union 1792 1665), (14, .union 1793 45), (3, .union 1793 47), (10, .union 1793 143),
  (8, .union 1793 1578), (6, .union 1793 1607), (3, .union 1793 1612), (10, .union 1796 141), (14, .union 1796 1603),
  (19, .union 1796 1633), (18, .union 1798 1664), (7, .union 1799 1664), (92, .union 1800 1537), (48, .union 1801 355),
  (16, .union 1802 1664), (3, .union 1803 1664), (18, .union 1804 1537), (3, .union 1805 1568), (22, .union 1805 1600),
  (22, .union 1824 355), (54, .union 1824 1537), (6, .union 1824 1600), (1, .union 1824 1664), (9, .union 1824 1794),
  (16, .union 1826 1537), (12, .union 1828 1537), (16, .union 1832 1537), (1, .union 1856 227), (82, .union 1856 233),
  (4, .union 1858 1537), (6, .union 1860 1537), (22, .union 1864 1537), (81, .union 1920 227), (38, .union 1920 1542),
  (9, .union 1922 1537), (8, .union 1924 1537), (3, .union 1924 1568), (9, .union 1928 1537), (2, .union 1953 1600),
  (46, .union 1953 1794), (40, .union 1953 1796), (83, .union 1985 1568), (38, .union 1985 1794), (11, .union 1985 1796),
  (1100, .known 2047), (721, .known 2046), (837, .known 2045), (840, .known 2043), (836, .known 2039),
  (1000, .known 2031), (192, .fixed 35 false), (193, .fixed 37 false), (232, .fixed 38 false), (192, .fixed 41 false),
  (230, .fixed 42 false), (231, .fixed 44 false), (190, .fixed 67 false), (191, .fixed 69 false), (230, .fixed 70 false),
  (190, .fixed 73 false), (229, .fixed 74 false), (230, .fixed 76 false), (193, .fixed 131 false), (195, .fixed 133 false),
  (233, .fixed 134 false), (193, .fixed 137 false), (232, .fixed 138 false), (233, .fixed 140 false), (194, .fixed 259 false),
  (196, .fixed 261 false), (234, .fixed 262 false), (194, .fixed 265 false), (233, .fixed 266 false), (234, .fixed 268 false),
  (184, .fixed 97 false), (222, .fixed 98 false), (224, .fixed 100 false), (222, .fixed 104 false), (187, .fixed 161 false),
  (226, .fixed 162 false), (227, .fixed 164 false), (225, .fixed 168 false), (185, .fixed 193 false), (224, .fixed 194 false),
  (225, .fixed 196 false), (224, .fixed 200 false), (188, .fixed 289 false), (227, .fixed 290 false), (228, .fixed 292 false),
  (226, .fixed 296 false), (186, .fixed 321 false), (225, .fixed 322 false), (226, .fixed 324 false), (225, .fixed 328 false),
  (190, .fixed 385 false), (228, .fixed 386 false), (229, .fixed 388 false), (228, .fixed 392 false), (199, .fixed 7 false),
  (198, .fixed 11 false), (199, .fixed 13 false), (238, .fixed 14 false), (20150, .fixed 1537 true)]

def fiveTree24Node15 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix15 :=
  .leaf fiveTree24Combo15 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix15
    fiveTree24Combo15 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node15

end UnionClosedBoundary.FiniteMask
