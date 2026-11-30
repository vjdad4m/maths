import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo14 : ShapeLPCombo 11 := [
  (186, .score 0), (190, .score 1), (175, .score 2), (53, .score 3), (53, .score 4),
  (79, .score 6), (79, .score 7), (79, .score 8), (105, .score 9), (436, .union 11 7),
  (435, .union 19 7), (463, .union 29 7), (762, .union 30 7), (425, .union 75 7), (564, .union 77 7),
  (526, .union 78 7), (425, .union 83 7), (564, .union 85 7), (526, .union 86 7), (998, .union 89 7),
  (5, .union 89 21), (1571, .union 90 7), (51, .union 90 14), (425, .union 139 7), (564, .union 141 7),
  (526, .union 142 7), (425, .union 147 7), (564, .union 149 7), (526, .union 150 7), (1448, .union 154 7),
  (175, .union 154 153), (1121, .union 156 7), (51, .union 156 14), (5, .union 156 25), (188, .union 195 7),
  (327, .union 197 7), (290, .union 198 7), (298, .union 201 7), (23, .union 201 156), (1386, .union 202 7),
  (1227, .union 204 7), (294, .union 204 13), (466, .union 209 27), (1386, .union 210 7), (1525, .union 212 7),
  (2060, .union 216 7), (505, .union 216 11), (56, .union 216 14), (1000, .union 218 7), (1170, .union 220 7),
  (425, .union 267 7), (564, .union 269 7), (526, .union 270 7), (425, .union 275 7), (564, .union 277 7),
  (526, .union 278 7), (808, .union 282 7), (1761, .union 284 7), (188, .union 323 7), (327, .union 325 7),
  (290, .union 326 7), (1424, .union 329 7), (385, .union 330 7), (1000, .union 330 25), (1101, .union 332 7),
  (1386, .union 337 7), (1525, .union 340 7), (2452, .union 344 7), (991, .union 345 7), (55, .union 345 11),
  (1, .union 345 26), (271, .union 346 19), (787, .union 348 7), (188, .union 387 7), (327, .union 389 7),
  (290, .union 390 7), (1386, .union 394 7), (1525, .union 396 7), (1424, .union 401 7), (1141, .union 402 7),
  (346, .union 404 7), (294, .union 404 21), (210, .union 404 281), (2621, .union 408 7), (966, .union 409 7),
  (643, .union 410 7), (2336, .union 448 7), (915, .union 452 7), (2384, .union 456 7), (647, .union 457 7),
  (111, .union 457 22), (711, .union 458 7), (881, .union 460 7), (2384, .union 464 7), (757, .union 465 7),
  (601, .union 466 7), (111, .union 466 25), (881, .union 468 7), (2221, .union 472 7), (116, .union 473 7),
  (61, .union 474 7), (262, .union 476 7), (2861, .union 480 7), (6, .union 482 282), (968, .union 484 7),
  (2803, .union 488 7), (803, .union 489 7), (750, .union 490 7), (950, .union 492 7), (2803, .union 496 7),
  (804, .union 497 7), (749, .union 498 7), (1, .union 498 15), (950, .union 500 7), (2534, .union 504 7),
  (57, .union 505 7), (225, .union 508 7), (950, .union 1538 449), (993, .union 1540 281), (808, .union 1540 282),
  (624, .union 1541 7), (597, .union 1542 7), (50, .union 1542 28), (1979, .union 1544 7), (237, .union 1544 449),
  (675, .union 1544 481), (357, .union 1545 410), (1170, .union 1545 412), (373, .union 1545 452), (665, .union 1546 481),
  (1129, .union 1548 482), (251, .union 1549 332), (38, .union 1549 337), (243, .union 1550 7), (2453, .union 1552 7),
  (438, .union 1552 13), (195, .union 1553 27), (1210, .union 1553 92), (496, .union 1553 484), (882, .union 1554 209),
  (119, .union 1555 281), (224, .union 1556 89), (1155, .union 1556 338), (169, .union 1556 344), (231, .union 1559 338),
  (3097, .union 1560 7), (139, .union 1561 404), (75, .union 1562 209), (1149, .union 1562 450), (338, .union 1564 7),
  (443, .union 1564 26), (46, .union 1564 404), (799, .union 1600 7), (290, .union 1600 19), (779, .union 1600 21),
  (338, .union 1601 281), (1102, .union 1602 201), (245, .union 1602 402), (1, .union 1602 489), (1765, .union 1604 7),
  (2861, .union 1608 7), (968, .union 1609 7), (530, .union 1612 22), (2124, .union 1616 7), (337, .union 1616 29),
  (400, .union 1616 346), (1340, .union 1617 7), (366, .union 1618 7), (690, .union 1618 1537), (238, .union 1618 1540),
  (1046, .union 1620 217), (2803, .union 1624 7), (804, .union 1625 7), (749, .union 1626 7), (950, .union 1628 7),
  (2563, .union 1664 7), (144, .union 1664 404), (26, .union 1665 21), (1382, .union 1665 26), (108, .union 1665 393),
  (1626, .union 1666 28), (934, .union 1668 1612), (2778, .union 1672 7), (83, .union 1672 14), (46, .union 1673 7),
  (1294, .union 1673 1610), (980, .union 1674 1537), (314, .union 1674 1600), (1005, .union 1676 7), (289, .union 1676 1537),
  (169, .union 1676 1620), (2366, .union 1680 7), (338, .union 1680 393), (158, .union 1680 482), (360, .union 1681 28),
  (980, .union 1681 1538), (526, .union 1682 1600), (372, .union 1682 1609), (1463, .union 1684 7), (2803, .union 1688 7),
  (804, .union 1689 7), (749, .union 1690 7), (950, .union 1692 7), (2625, .union 1728 7), (713, .union 1729 7),
  (338, .union 1729 153), (885, .union 1730 7), (120, .union 1730 1542), (345, .union 1732 404), (162, .union 1732 1682),
  (2514, .union 1736 7), (463, .union 1737 7), (722, .union 1738 7), (1542, .union 1740 7), (2514, .union 1744 7),
  (463, .union 1745 7), (934, .union 1746 7), (609, .union 1748 7), (2192, .union 1752 7), (2537, .union 1792 7),
  (170, .union 1792 1539), (980, .union 1793 1554), (234, .union 1793 1682), (450, .union 1793 1732), (26, .union 1794 7),
  (119, .union 1794 1547), (925, .union 1794 1564), (434, .union 1796 22), (74, .union 1796 1558), (574, .union 1796 1561),
  (683, .union 1796 1601), (2861, .union 1800 7), (968, .union 1801 7), (372, .union 1801 1668), (834, .union 1802 14),
  (460, .union 1802 1668), (204, .union 1804 25), (281, .union 1804 153), (978, .union 1804 393), (2861, .union 1808 7),
  (560, .union 1809 156), (289, .union 1809 1557), (968, .union 1810 7), (101, .union 1812 26), (329, .union 1812 346),
  (218, .union 1812 1732), (491, .union 1812 1809), (326, .union 1812 1810), (2803, .union 1816 7), (804, .union 1817 7),
  (749, .union 1818 7), (950, .union 1820 7), (2445, .union 1856 7), (180, .union 1856 1541), (773, .union 1857 7),
  (278, .union 1857 1602), (1005, .union 1858 7), (601, .union 1860 153), (573, .union 1860 1546), (2514, .union 1864 7),
  (463, .union 1865 7), (408, .union 1866 7), (609, .union 1868 7), (2514, .union 1872 7), (463, .union 1873 7),
  (408, .union 1874 7), (609, .union 1876 7), (2192, .union 1880 7), (2625, .union 1920 7), (495, .union 1921 1539),
  (556, .union 1921 1794), (424, .union 1922 7), (265, .union 1922 153), (168, .union 1922 1558), (147, .union 1922 1665),
  (1175, .union 1924 7), (2514, .union 1928 7), (570, .union 1929 7), (408, .union 1930 7), (609, .union 1932 7),
  (2514, .union 1936 7), (463, .union 1937 7), (408, .union 1938 7), (752, .union 1940 7), (2192, .union 1944 7),
  (2225, .union 1984 7), (121, .union 1985 7), (67, .union 1986 7), (267, .union 1988 7), (1851, .union 1992 7),
  (1851, .union 2000 7), (372, .union 2008 13), (643, .union 2008 1601), (248, .union 2008 1620), (2539, .union 2016 7),
  (63, .union 2017 7), (232, .union 2020 7), (637, .union 2024 25), (551, .union 2024 92), (383, .union 2024 348),
  (130, .union 2024 1548), (358, .union 2024 1562), (433, .union 2032 89), (4, .union 2032 204), (172, .union 2032 332),
  (80, .union 2032 409), (453, .union 2032 1556), (916, .union 2032 1561), (624, .union 2040 1546), (742, .union 2040 1548),
  (11000, .known 2047), (6094, .known 2046), (6006, .known 2045), (6330, .known 2043), (8888, .known 2039),
  (8888, .known 2031), (10000, .known 2015), (812, .fixed 67 false), (920, .fixed 69 false), (891, .fixed 70 false),
  (1773, .fixed 73 false), (1743, .fixed 74 false), (1851, .fixed 76 false), (1773, .fixed 81 false), (1743, .fixed 82 false),
  (1851, .fixed 84 false), (2704, .fixed 88 false), (812, .fixed 131 false), (920, .fixed 133 false), (891, .fixed 134 false),
  (1773, .fixed 137 false), (1743, .fixed 138 false), (1851, .fixed 140 false), (1773, .fixed 145 false), (1743, .fixed 146 false),
  (1851, .fixed 148 false), (2704, .fixed 152 false), (812, .fixed 259 false), (920, .fixed 261 false), (891, .fixed 262 false),
  (1773, .fixed 265 false), (1743, .fixed 266 false), (1851, .fixed 268 false), (1773, .fixed 273 false), (1743, .fixed 274 false),
  (1851, .fixed 276 false), (2704, .fixed 280 false), (1589, .fixed 193 false), (1560, .fixed 194 false), (1668, .fixed 196 false),
  (2520, .fixed 200 false), (2520, .fixed 208 false), (1589, .fixed 321 false), (1560, .fixed 322 false), (1668, .fixed 324 false),
  (2520, .fixed 328 false), (2520, .fixed 336 false), (1589, .fixed 385 false), (1560, .fixed 386 false), (1668, .fixed 388 false),
  (2520, .fixed 392 false), (2520, .fixed 400 false), (194089, .fixed 7 true)]

def sixTree12Node14 : ShapeUnsat 11 sixTree12Shape sixTree12Fix14 :=
  .leaf sixTree12Combo14 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix14
    sixTree12Combo14 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node14

end UnionClosedBoundary.FiniteMask
