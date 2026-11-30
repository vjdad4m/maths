import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo12 : ShapeLPCombo 11 := [
  (125, .score 0), (139, .score 1), (59, .score 2), (62, .score 3), (173, .score 5),
  (155, .score 6), (75, .score 7), (75, .score 8), (138, .score 9), (131, .union 46 45),
  (78, .union 99 39), (513, .union 99 43), (976, .union 99 46), (702, .union 99 71), (675, .union 99 75),
  (80, .union 99 77), (1203, .union 99 78), (374, .union 101 99), (1422, .union 135 99), (1341, .union 139 99),
  (1269, .union 141 99), (1989, .union 142 99), (396, .union 163 99), (729, .union 165 99), (278, .union 166 99),
  (715, .union 169 99), (413, .union 170 99), (243, .union 170 106), (308, .union 170 169), (417, .union 173 108),
  (33, .union 174 143), (558, .union 195 99), (66, .union 206 79), (550, .union 206 99), (252, .union 225 99),
  (126, .union 226 99), (1148, .union 263 99), (1037, .union 267 99), (358, .union 267 204), (1838, .union 269 99),
  (1551, .union 270 99), (396, .union 291 99), (600, .union 293 232), (275, .union 293 263), (956, .union 294 99),
  (35, .union 294 269), (651, .union 297 228), (438, .union 297 270), (573, .union 301 143), (419, .union 302 99),
  (558, .union 323 99), (326, .union 325 99), (155, .union 325 201), (1251, .union 329 99), (252, .union 353 99),
  (126, .union 354 99), (242, .union 356 293), (605, .union 356 326), (181, .union 360 99), (638, .union 360 298),
  (441, .union 387 204), (644, .union 387 330), (1998, .union 389 99), (1152, .union 390 99), (720, .union 390 197),
  (325, .union 391 172), (622, .union 393 99), (1845, .union 394 99), (1923, .union 396 99), (1636, .union 397 99),
  (66, .union 398 78), (920, .union 398 99), (120, .union 398 102), (54, .union 399 99), (972, .union 417 332),
  (846, .union 418 99), (363, .union 421 99), (1539, .union 424 99), (242, .union 426 269), (1123, .union 428 99),
  (1090, .union 449 99), (765, .union 450 300), (242, .union 450 364), (1066, .union 452 15), (171, .union 452 45),
  (491, .union 452 99), (473, .union 454 15), (43, .union 457 99), (433, .union 457 330), (118, .union 457 395),
  (22, .union 460 101), (702, .union 480 99), (99, .union 484 398), (15, .union 488 397), (747, .union 496 99),
  (26, .union 500 99), (698, .union 1539 45), (350, .union 1539 325), (337, .union 1539 456), (1096, .union 1541 201),
  (12, .union 1541 271), (547, .union 1541 326), (48, .union 1542 330), (1491, .union 1542 420), (440, .union 1542 458),
  (934, .union 1543 271), (233, .union 1545 45), (104, .union 1545 197), (1125, .union 1545 202), (506, .union 1545 333),
  (712, .union 1546 166), (156, .union 1546 453), (564, .union 1546 460), (345, .union 1547 77), (556, .union 1547 99),
  (2077, .union 1548 99), (385, .union 1548 174), (210, .union 1548 398), (1749, .union 1549 99), (32, .union 1549 460),
  (1627, .union 1550 99), (195, .union 1551 228), (560, .union 1569 99), (519, .union 1569 1546), (1673, .union 1572 99),
  (560, .union 1573 99), (1646, .union 1576 99), (470, .union 1577 453), (373, .union 1578 99), (703, .union 1580 460),
  (1115, .union 1602 99), (1357, .union 1604 172), (478, .union 1604 391), (758, .union 1605 99), (604, .union 1606 99),
  (156, .union 1608 173), (934, .union 1608 1570), (724, .union 1609 99), (571, .union 1610 99), (652, .union 1612 395),
  (809, .union 1632 99), (230, .union 1636 99), (67, .union 1640 169), (1961, .union 1665 99), (1835, .union 1666 99),
  (40, .union 1667 99), (718, .union 1667 1608), (2555, .union 1668 99), (1638, .union 1669 99), (351, .union 1670 198),
  (1133, .union 1670 456), (2202, .union 1672 99), (326, .union 1672 298), (1223, .union 1673 99), (151, .union 1673 387),
  (231, .union 1673 456), (453, .union 1674 197), (998, .union 1674 204), (2331, .union 1676 99), (1040, .union 1677 99),
  (859, .union 1678 99), (462, .union 1696 39), (383, .union 1696 332), (42, .union 1696 387), (642, .union 1696 396),
  (264, .union 1697 333), (10, .union 1697 393), (110, .union 1697 1545), (230, .union 1698 99), (174, .union 1700 99),
  (490, .union 1700 332), (44, .union 1700 449), (403, .union 1700 1541), (1077, .union 1704 99), (150, .union 1728 102),
  (369, .union 1728 105), (387, .union 1728 165), (276, .union 1728 422), (427, .union 1730 1729), (1308, .union 1732 99),
  (1223, .union 1736 99), (51, .union 1736 488), (54, .union 1760 334), (918, .union 1793 300), (82, .union 1793 398),
  (396, .union 1793 425), (13, .union 1793 1551), (551, .union 1793 1580), (969, .union 1794 77), (66, .union 1794 421),
  (799, .union 1794 1612), (758, .union 1795 99), (2553, .union 1796 99), (2, .union 1796 172), (1638, .union 1797 99),
  (1484, .union 1798 99), (39, .union 1799 1574), (2528, .union 1800 99), (1605, .union 1801 99), (57, .union 1802 1577),
  (1240, .union 1802 1601), (154, .union 1802 1729), (2331, .union 1804 99), (1040, .union 1805 99), (859, .union 1806 99),
  (225, .union 1824 99), (1304, .union 1824 393), (384, .union 1825 99), (35, .union 1826 393), (340, .union 1828 143),
  (770, .union 1828 205), (1077, .union 1832 99), (417, .union 1836 99), (1691, .union 1856 99), (581, .union 1857 99),
  (427, .union 1858 99), (847, .union 1860 141), (48, .union 1860 204), (219, .union 1860 232), (195, .union 1860 1826),
  (516, .union 1864 99), (563, .union 1864 334), (47, .union 1864 1541), (19, .union 1864 1570), (130, .union 1864 1640),
  (650, .union 1868 99), (54, .union 1888 139), (2411, .union 1920 99), (1084, .union 1921 99), (378, .union 1921 1728),
  (1177, .union 1922 99), (131, .union 1922 1728), (2188, .union 1924 99), (871, .union 1925 99), (689, .union 1926 99),
  (2155, .union 1928 99), (832, .union 1929 99), (650, .union 1930 99), (801, .union 1932 198), (447, .union 1932 325),
  (75, .union 1932 420), (367, .union 1932 1574), (934, .union 1952 99), (248, .union 1956 1740), (208, .union 1960 99),
  (342, .union 1984 99), (546, .union 1984 108), (242, .union 1984 236), (481, .union 1988 99), (39, .union 1992 1671),
  (403, .union 1992 1740), (11000, .known 2047), (7377, .known 2046), (7083, .known 2045), (8764, .known 2043),
  (8701, .known 2039), (10000, .known 2031), (943, .fixed 35 false), (1504, .fixed 37 false), (1406, .fixed 38 false),
  (1482, .fixed 41 false), (1385, .fixed 42 false), (1945, .fixed 44 false), (1069, .fixed 67 false), (1629, .fixed 69 false),
  (1531, .fixed 70 false), (1608, .fixed 73 false), (1510, .fixed 74 false), (2070, .fixed 76 false), (1629, .fixed 131 false),
  (2189, .fixed 133 false), (2092, .fixed 134 false), (2168, .fixed 137 false), (2070, .fixed 138 false), (2631, .fixed 140 false),
  (1629, .fixed 259 false), (2189, .fixed 261 false), (2092, .fixed 262 false), (2168, .fixed 265 false), (2070, .fixed 266 false),
  (2631, .fixed 268 false), (831, .fixed 97 false), (733, .fixed 98 false), (1294, .fixed 100 false), (1272, .fixed 104 false),
  (1391, .fixed 161 false), (1294, .fixed 162 false), (1854, .fixed 164 false), (1833, .fixed 168 false), (1517, .fixed 193 false),
  (1419, .fixed 194 false), (1979, .fixed 196 false), (1958, .fixed 200 false), (1391, .fixed 289 false), (1294, .fixed 290 false),
  (1854, .fixed 292 false), (1833, .fixed 296 false), (1517, .fixed 321 false), (1419, .fixed 322 false), (1979, .fixed 324 false),
  (1958, .fixed 328 false), (2077, .fixed 385 false), (1979, .fixed 386 false), (2539, .fixed 388 false), (2518, .fixed 392 false),
  (1741, .fixed 7 false), (1720, .fixed 11 false), (2280, .fixed 13 false), (2183, .fixed 14 false), (2160, .fixed 1537 false),
  (2063, .fixed 1538 false), (2623, .fixed 1540 false), (2602, .fixed 1544 false), (1181, .fixed 224 false), (1181, .fixed 352 false),
  (1741, .fixed 416 false), (1867, .fixed 448 false), (1825, .fixed 1568 false), (1950, .fixed 1600 false), (2510, .fixed 1664 false),
  (2510, .fixed 1792 false), (112234, .fixed 99 true)]

def fiveTree24Node12 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix12 :=
  .leaf fiveTree24Combo12 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix12
    fiveTree24Combo12 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node12

end UnionClosedBoundary.FiniteMask
