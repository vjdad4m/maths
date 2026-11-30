import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo28 : ShapeLPCombo 11 := [
  (197, .score 0), (200, .score 1), (49, .score 2), (49, .score 3), (251, .score 5),
  (49, .score 6), (49, .score 7), (49, .score 8), (105, .score 9), (874, .union 35 7),
  (874, .union 35 11), (1927, .union 35 13), (290, .union 44 35), (1278, .union 67 35), (536, .union 71 35),
  (536, .union 75 35), (1890, .union 77 35), (1463, .union 78 35), (1552, .union 100 35), (76, .union 101 35),
  (53, .union 102 35), (1552, .union 104 35), (76, .union 105 35), (53, .union 106 35), (198, .union 108 14),
  (874, .union 131 35), (536, .union 135 35), (536, .union 139 35), (641, .union 141 35), (1867, .union 142 35),
  (1552, .union 164 35), (76, .union 165 35), (53, .union 166 35), (1552, .union 168 35), (76, .union 169 35),
  (53, .union 170 35), (845, .union 172 35), (562, .union 172 141), (536, .union 195 35), (1486, .union 197 35),
  (1867, .union 198 35), (1890, .union 201 35), (56, .union 202 35), (3032, .union 204 35), (1655, .union 205 35),
  (330, .union 206 141), (403, .union 206 197), (1552, .union 224 35), (76, .union 225 35), (53, .union 226 35),
  (1407, .union 232 35), (874, .union 259 35), (536, .union 263 35), (536, .union 267 35), (890, .union 269 35),
  (1075, .union 270 35), (1552, .union 292 35), (76, .union 293 35), (53, .union 294 35), (1552, .union 296 35),
  (76, .union 297 35), (53, .union 298 35), (1388, .union 300 35), (536, .union 323 35), (1486, .union 325 35),
  (1867, .union 326 35), (390, .union 329 35), (1711, .union 330 35), (3221, .union 332 35), (1466, .union 333 35),
  (1552, .union 352 35), (76, .union 353 35), (53, .union 354 35), (1347, .union 356 202), (1252, .union 360 35),
  (156, .union 360 330), (536, .union 387 35), (380, .union 389 35), (1867, .union 390 35), (937, .union 393 35),
  (1867, .union 394 35), (3221, .union 396 35), (1283, .union 397 35), (372, .union 397 44), (1552, .union 416 35),
  (76, .union 417 35), (53, .union 418 35), (1106, .union 420 35), (549, .union 424 35), (858, .union 424 206),
  (184, .union 428 35), (2962, .union 448 35), (600, .union 449 428), (733, .union 450 329), (3221, .union 452 35),
  (511, .union 453 35), (115, .union 453 78), (955, .union 454 35), (3221, .union 456 35), (174, .union 457 35),
  (407, .union 457 228), (792, .union 457 270), (490, .union 458 35), (758, .union 458 453), (3282, .union 460 35),
  (1222, .union 461 35), (1189, .union 462 35), (391, .union 480 35), (357, .union 484 141), (188, .union 484 333),
  (802, .union 488 35), (263, .union 488 334), (525, .union 492 35), (1609, .union 496 35), (1168, .union 500 35),
  (1168, .union 504 35), (529, .union 508 35), (371, .union 1537 35), (1134, .union 1537 450), (1498, .union 1538 35),
  (412, .union 1539 35), (2921, .union 1540 35), (631, .union 1541 334), (197, .union 1541 449), (672, .union 1541 454),
  (509, .union 1542 35), (403, .union 1542 325), (901, .union 1542 364), (2921, .union 1544 35), (509, .union 1545 35),
  (733, .union 1545 334), (594, .union 1545 389), (520, .union 1546 484), (3167, .union 1548 35), (1590, .union 1549 35),
  (19, .union 1550 35), (281, .union 1550 457), (36, .union 1568 206), (271, .union 1572 453), (352, .union 1576 398),
  (1000, .union 1580 269), (2921, .union 1600 35), (1083, .union 1601 1572), (261, .union 1601 1576), (403, .union 1602 108),
  (3167, .union 1604 35), (701, .union 1605 1550), (1000, .union 1606 35), (3167, .union 1608 35), (1271, .union 1609 35),
  (318, .union 1609 1602), (492, .union 1610 1601), (225, .union 1610 1606), (3217, .union 1612 35), (1145, .union 1613 35),
  (1509, .union 1614 35), (509, .union 1632 35), (844, .union 1632 1610), (609, .union 1636 35), (391, .union 1636 1605),
  (337, .union 1640 35), (663, .union 1640 1602), (448, .union 1644 35), (2921, .union 1664 35), (363, .union 1665 44),
  (810, .union 1665 1546), (430, .union 1665 1602), (509, .union 1666 35), (323, .union 1666 108), (3167, .union 1668 35),
  (1590, .union 1669 35), (19, .union 1670 35), (188, .union 1670 204), (216, .union 1670 389), (741, .union 1670 1576),
  (3167, .union 1672 35), (573, .union 1673 35), (1016, .union 1673 480), (397, .union 1674 14), (1035, .union 1674 35),
  (130, .union 1674 44), (3217, .union 1676 35), (1145, .union 1677 35), (1509, .union 1678 35), (464, .union 1696 202),
  (364, .union 1696 449), (700, .union 1700 389), (300, .union 1700 393), (1000, .union 1704 228), (448, .union 1708 35),
  (3167, .union 1728 35), (1590, .union 1729 35), (164, .union 1730 364), (381, .union 1730 1537), (397, .union 1730 1670),
  (3217, .union 1732 35), (1145, .union 1733 35), (1509, .union 1734 35), (3217, .union 1736 35), (1145, .union 1737 35),
  (1112, .union 1738 35), (3068, .union 1740 35), (503, .union 1741 35), (654, .union 1742 35), (19, .union 1760 35),
  (484, .union 1760 1546), (498, .union 1760 1605), (448, .union 1764 35), (448, .union 1768 35), (699, .union 1772 35),
  (1953, .union 1792 35), (397, .union 1792 44), (288, .union 1792 78), (282, .union 1792 428), (1275, .union 1793 398),
  (561, .union 1793 1550), (1814, .union 1794 35), (3167, .union 1796 35), (1562, .union 1798 35), (3167, .union 1800 35),
  (1193, .union 1801 35), (397, .union 1801 329), (369, .union 1802 329), (1193, .union 1802 1797), (3217, .union 1804 35),
  (1145, .union 1805 35), (1112, .union 1806 35), (255, .union 1824 14), (729, .union 1824 449), (369, .union 1824 1538),
  (337, .union 1827 1606), (47, .union 1828 35), (301, .union 1828 108), (652, .union 1828 393), (584, .union 1832 14),
  (416, .union 1832 35), (845, .union 1836 35), (3167, .union 1856 35), (115, .union 1857 14), (1474, .union 1857 1568),
  (1562, .union 1858 35), (3217, .union 1860 35), (1145, .union 1861 35), (1112, .union 1862 35), (3217, .union 1864 35),
  (1542, .union 1865 35), (1112, .union 1866 35), (3068, .union 1868 35), (503, .union 1869 35), (754, .union 1870 35),
  (359, .union 1888 14), (47, .union 1888 35), (60, .union 1888 356), (301, .union 1888 420), (233, .union 1888 1665),
  (509, .union 1892 35), (448, .union 1896 35), (3167, .union 1920 35), (573, .union 1921 35), (620, .union 1921 1730),
  (397, .union 1921 1797), (1036, .union 1922 35), (526, .union 1922 1696), (3217, .union 1924 35), (1542, .union 1925 35),
  (1112, .union 1926 35), (3217, .union 1928 35), (1145, .union 1929 35), (1112, .union 1930 35), (3068, .union 1932 35),
  (1097, .union 1933 35), (465, .union 1934 35), (19, .union 1952 300), (981, .union 1952 1666), (448, .union 1956 35),
  (448, .union 1960 35), (3217, .union 1984 35), (1145, .union 1985 35), (1112, .union 1986 35), (3068, .union 1988 35),
  (700, .union 1989 35), (465, .union 1990 35), (3068, .union 1992 35), (503, .union 1993 35), (465, .union 1994 35),
  (536, .union 1996 15), (76, .union 1996 45), (53, .union 1996 46), (183, .union 1996 108), (1065, .union 1996 236),
  (379, .union 1996 458), (70, .union 1996 1539), (337, .union 1996 1541), (23, .union 1996 1569), (448, .union 2016 35),
  (440, .union 2032 35), (11000, .known 2047), (5856, .known 2046), (5803, .known 2045), (8962, .known 2043),
  (8962, .known 2039), (10000, .known 2031), (246922, .fixed 35 true), (1927, .fixed 69 false), (1909, .fixed 70 false),
  (1927, .fixed 73 false), (1909, .fixed 74 false), (1927, .fixed 133 false), (1909, .fixed 134 false), (1927, .fixed 137 false),
  (1909, .fixed 138 false), (1927, .fixed 261 false), (1909, .fixed 262 false), (1927, .fixed 265 false), (1909, .fixed 266 false),
  (516, .fixed 97 false), (499, .fixed 98 false), (516, .fixed 161 false), (499, .fixed 162 false), (516, .fixed 289 false),
  (499, .fixed 290 false), (1927, .fixed 193 false), (1909, .fixed 194 false), (1927, .fixed 321 false), (1909, .fixed 322 false),
  (1927, .fixed 385 false), (1909, .fixed 386 false), (2962, .fixed 196 false), (2962, .fixed 200 false), (2962, .fixed 324 false),
  (2962, .fixed 328 false), (2962, .fixed 388 false), (2962, .fixed 392 false), (516, .fixed 37 false), (499, .fixed 38 false),
  (516, .fixed 41 false), (499, .fixed 42 false), (2962, .fixed 76 false), (2962, .fixed 140 false), (2962, .fixed 268 false)]

def fiveTree24Node28 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix28 :=
  .leaf fiveTree24Combo28 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix28
    fiveTree24Combo28 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node28

end UnionClosedBoundary.FiniteMask
