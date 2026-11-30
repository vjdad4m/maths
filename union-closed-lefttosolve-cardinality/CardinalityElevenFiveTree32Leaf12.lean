import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo12 : ShapeLPCombo 11 := [
  (15, .score 0), (8, .score 1), (8, .score 2), (18, .score 4), (10, .score 6),
  (10, .score 7), (10, .score 8), (20, .score 9), (10, .union 71 27), (59, .union 89 7),
  (11, .union 197 27), (69, .union 263 29), (30, .union 263 197), (12, .union 323 135), (61, .union 325 135),
  (61, .union 1537 23), (169, .union 1537 30), (64, .union 1537 31), (38, .union 1537 83), (38, .union 1537 85),
  (103, .union 1537 86), (173, .union 1537 90), (35, .union 1537 91), (173, .union 1537 92), (36, .union 1537 93),
  (114, .union 1537 94), (38, .union 1537 147), (38, .union 1537 149), (103, .union 1537 150), (173, .union 1537 154),
  (35, .union 1537 155), (173, .union 1537 156), (36, .union 1537 157), (114, .union 1537 158), (172, .union 1537 198),
  (128, .union 1537 208), (15, .union 1537 209), (79, .union 1537 210), (80, .union 1537 212), (150, .union 1537 216),
  (38, .union 1537 275), (38, .union 1537 277), (103, .union 1537 278), (173, .union 1537 282), (35, .union 1537 283),
  (173, .union 1537 284), (36, .union 1537 285), (114, .union 1537 286), (172, .union 1537 326), (128, .union 1537 336),
  (15, .union 1537 337), (79, .union 1537 338), (80, .union 1537 340), (150, .union 1537 344), (172, .union 1537 390),
  (128, .union 1537 400), (15, .union 1537 401), (79, .union 1537 402), (80, .union 1537 404), (150, .union 1537 408),
  (182, .union 1537 448), (85, .union 1537 449), (149, .union 1537 450), (6, .union 1537 451), (149, .union 1537 452),
  (7, .union 1537 453), (85, .union 1537 454), (193, .union 1537 480), (171, .union 1537 482), (171, .union 1537 484),
  (92, .union 1537 486), (50, .union 1538 89), (46, .union 1538 153), (46, .union 1538 281), (26, .union 1538 480),
  (36, .union 1538 481), (62, .union 1540 153), (25, .union 1540 195), (62, .union 1540 281), (56, .union 1540 481),
  (8, .union 1558 1537), (93, .union 1562 1537), (1, .union 1564 135), (93, .union 1564 1537), (108, .union 1600 389),
  (21, .union 1600 1554), (20, .union 1600 1556), (1, .union 1601 1543), (37, .union 1601 1552), (53, .union 1601 1560),
  (14, .union 1602 27), (9, .union 1602 29), (32, .union 1602 263), (43, .union 1602 387), (35, .union 1602 391),
  (14, .union 1603 1552), (11, .union 1604 27), (48, .union 1604 29), (65, .union 1604 387), (14, .union 1605 1560),
  (93, .union 1606 1537), (63, .union 1616 1537), (65, .union 1624 1537), (47, .union 1664 325), (37, .union 1664 1552),
  (61, .union 1664 1560), (9, .union 1664 1602), (32, .union 1664 1604), (17, .union 1665 27), (3, .union 1665 1556),
  (14, .union 1665 1600), (6, .union 1666 29), (27, .union 1666 30), (90, .union 1666 323), (1, .union 1666 1542),
  (21, .union 1666 1553), (9, .union 1666 1600), (52, .union 1668 71), (6, .union 1668 323), (35, .union 1668 327),
  (63, .union 1668 1556), (14, .union 1669 27), (94, .union 1670 1537), (99, .union 1680 1537), (43, .union 1684 1537),
  (127, .union 1688 1537), (45, .union 1728 1539), (30, .union 1728 1541), (34, .union 1728 1542), (23, .union 1728 1543),
  (83, .union 1730 1537), (97, .union 1732 1537), (17, .union 1792 27), (34, .union 1792 71), (23, .union 1792 195),
  (35, .union 1792 199), (65, .union 1792 1554), (14, .union 1792 1667), (24, .union 1793 71), (25, .union 1793 1552),
  (28, .union 1793 1560), (15, .union 1793 1561), (57, .union 1794 135), (66, .union 1794 197), (1, .union 1794 1543),
  (30, .union 1794 1665), (14, .union 1795 1602), (38, .union 1796 27), (10, .union 1796 71), (61, .union 1796 195),
  (20, .union 1796 1552), (27, .union 1796 1665), (14, .union 1797 1600), (93, .union 1798 1537), (63, .union 1808 1537),
  (44, .union 1810 1537), (65, .union 1816 1537), (50, .union 1856 1539), (48, .union 1856 1541), (34, .union 1856 1542),
  (64, .union 1858 1537), (65, .union 1860 1537), (43, .union 1920 7), (19, .union 1920 1539), (36, .union 1920 1541),
  (34, .union 1920 1542), (64, .union 1922 1537), (65, .union 1924 1537), (36, .union 1984 1542), (51, .union 1985 7),
  (38, .union 1985 1542), (17, .union 1985 1543), (34, .union 2016 7), (1100, .known 2047), (685, .known 2046),
  (835, .known 2045), (836, .known 2043), (1000, .known 2039), (1000, .known 2015), (168, .fixed 67 false),
  (168, .fixed 69 false), (218, .fixed 70 false), (168, .fixed 131 false), (168, .fixed 133 false), (218, .fixed 134 false),
  (168, .fixed 259 false), (168, .fixed 261 false), (218, .fixed 262 false), (150, .fixed 193 false), (200, .fixed 194 false),
  (200, .fixed 196 false), (150, .fixed 321 false), (200, .fixed 322 false), (200, .fixed 324 false), (150, .fixed 385 false),
  (200, .fixed 386 false), (200, .fixed 388 false), (95, .fixed 81 false), (145, .fixed 82 false), (146, .fixed 84 false),
  (95, .fixed 145 false), (145, .fixed 146 false), (146, .fixed 148 false), (95, .fixed 273 false), (145, .fixed 274 false),
  (146, .fixed 276 false), (113, .fixed 19 false), (114, .fixed 21 false), (164, .fixed 22 false), (168, .fixed 25 false),
  (218, .fixed 26 false), (218, .fixed 28 false), (200, .fixed 88 false), (200, .fixed 152 false), (200, .fixed 280 false),
  (6910, .fixed 1537 true)]

def fiveTree32Node12 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix12 :=
  .leaf fiveTree32Combo12 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix12
    fiveTree32Combo12 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node12

end UnionClosedBoundary.FiniteMask
