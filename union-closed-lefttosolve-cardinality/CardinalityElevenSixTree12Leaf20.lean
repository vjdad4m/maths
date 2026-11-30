import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo20 : ShapeLPCombo 11 := [
  (204, .score 0), (204, .score 1), (44, .score 2), (44, .score 3), (44, .score 4),
  (255, .score 6), (48, .score 7), (48, .score 8), (107, .score 9), (832, .union 67 7),
  (832, .union 67 11), (527, .union 67 15), (832, .union 67 19), (527, .union 67 23), (527, .union 67 27),
  (3067, .union 67 28), (282, .union 67 30), (1596, .union 76 67), (72, .union 77 67), (72, .union 78 67),
  (1596, .union 84 67), (72, .union 85 67), (72, .union 86 67), (1596, .union 88 67), (72, .union 89 67),
  (72, .union 90 67), (804, .union 131 67), (491, .union 135 67), (491, .union 139 67), (669, .union 141 30),
  (1133, .union 141 67), (126, .union 141 92), (1587, .union 142 67), (491, .union 147 67), (1927, .union 149 67),
  (1, .union 150 67), (1927, .union 153 67), (1, .union 154 67), (3364, .union 156 67), (1303, .union 158 67),
  (450, .union 193 67), (146, .union 194 67), (1568, .union 196 67), (36, .union 197 67), (36, .union 198 67),
  (1568, .union 200 67), (36, .union 201 67), (36, .union 202 67), (681, .union 204 67), (792, .union 204 154),
  (1568, .union 208 67), (36, .union 209 67), (36, .union 210 67), (1473, .union 212 67), (1473, .union 216 67),
  (1200, .union 220 157), (500, .union 259 67), (491, .union 263 67), (491, .union 267 67), (789, .union 269 67),
  (1927, .union 270 67), (491, .union 275 67), (1927, .union 281 67), (1184, .union 282 67), (317, .union 282 92),
  (3364, .union 284 67), (1303, .union 285 67), (669, .union 286 277), (450, .union 321 67), (450, .union 322 67),
  (1568, .union 324 67), (36, .union 325 67), (36, .union 326 67), (1568, .union 328 67), (217, .union 329 67),
  (36, .union 330 67), (684, .union 332 67), (1568, .union 336 67), (36, .union 337 67), (36, .union 338 67),
  (1473, .union 340 67), (289, .union 344 67), (1820, .union 385 67), (535, .union 386 67), (1561, .union 389 67),
  (110, .union 389 282), (1891, .union 390 67), (3010, .union 392 67), (442, .union 393 67), (1066, .union 394 92),
  (452, .union 394 285), (44, .union 394 385), (3016, .union 396 67), (1711, .union 397 67), (3010, .union 400 67),
  (1013, .union 401 30), (442, .union 402 67), (44, .union 402 401), (1543, .union 404 67), (1473, .union 405 67),
  (1711, .union 406 67), (1510, .union 408 67), (1711, .union 409 67), (1506, .union 410 67), (3467, .union 412 67),
  (867, .union 413 67), (487, .union 413 332), (1354, .union 414 67), (63, .union 448 278), (571, .union 448 393),
  (600, .union 448 401), (29, .union 456 385), (1156, .union 460 398), (759, .union 468 150), (192, .union 468 154),
  (353, .union 472 157), (239, .union 472 405), (492, .union 476 67), (205, .union 476 410), (1836, .union 480 67),
  (1645, .union 484 67), (1645, .union 488 67), (1275, .union 492 67), (1645, .union 496 67), (1275, .union 500 67),
  (1275, .union 504 67), (727, .union 508 67), (957, .union 1537 386), (525, .union 1537 388), (305, .union 1537 448),
  (35, .union 1537 472), (1822, .union 1538 67), (943, .union 1540 286), (1784, .union 1540 404), (212, .union 1540 464),
  (1291, .union 1541 67), (948, .union 1542 67), (2414, .union 1544 67), (401, .union 1544 386), (124, .union 1544 394),
  (1170, .union 1545 67), (630, .union 1545 408), (218, .union 1546 278), (1184, .union 1546 344), (398, .union 1546 452),
  (3236, .union 1548 67), (1600, .union 1549 67), (1071, .union 1550 277), (529, .union 1550 472), (2408, .union 1552 67),
  (531, .union 1552 269), (1176, .union 1553 67), (1800, .union 1554 388), (2981, .union 1556 67), (256, .union 1556 150),
  (1484, .union 1557 278), (855, .union 1558 67), (188, .union 1558 277), (162, .union 1558 278), (302, .union 1558 332),
  (3236, .union 1560 67), (1600, .union 1561 67), (43, .union 1562 67), (195, .union 1562 401), (3356, .union 1564 67),
  (1209, .union 1565 67), (1222, .union 1566 67), (824, .union 1600 29), (645, .union 1600 67), (1345, .union 1604 67),
  (878, .union 1608 393), (212, .union 1608 408), (43, .union 1612 67), (316, .union 1612 282), (685, .union 1612 388),
  (1140, .union 1616 29), (192, .union 1616 154), (13, .union 1616 1565), (1044, .union 1620 67), (220, .union 1624 389),
  (509, .union 1624 1541), (565, .union 1628 67), (2911, .union 1664 67), (596, .union 1665 456), (852, .union 1665 1542),
  (316, .union 1665 1624), (725, .union 1666 67), (1039, .union 1666 452), (2944, .union 1668 67), (256, .union 1668 1608),
  (644, .union 1669 67), (912, .union 1669 150), (1351, .union 1670 67), (205, .union 1670 468), (3200, .union 1672 67),
  (184, .union 1673 67), (144, .union 1673 286), (1556, .union 1674 67), (3311, .union 1676 67), (1170, .union 1677 67),
  (1170, .union 1678 67), (3200, .union 1680 67), (739, .union 1681 67), (1225, .union 1682 464), (3311, .union 1684 67),
  (1170, .union 1685 67), (1426, .union 1686 67), (3311, .union 1688 67), (1170, .union 1689 67), (1170, .union 1690 67),
  (3245, .union 1692 67), (606, .union 1693 67), (606, .union 1694 67), (312, .union 1732 396), (357, .union 1732 402),
  (331, .union 1732 1682), (816, .union 1736 1681), (769, .union 1740 67), (1000, .union 1744 67), (513, .union 1748 67),
  (513, .union 1752 67), (2911, .union 1792 67), (455, .union 1793 402), (1309, .union 1793 1728), (116, .union 1794 1557),
  (1229, .union 1794 1673), (3063, .union 1796 67), (137, .union 1796 142), (556, .union 1797 398), (307, .union 1797 402),
  (1014, .union 1798 67), (286, .union 1798 402), (3200, .union 1800 67), (1556, .union 1801 67), (607, .union 1802 269),
  (693, .union 1802 1797), (256, .union 1802 1798), (3311, .union 1804 67), (1170, .union 1805 67), (1426, .union 1806 67),
  (3200, .union 1808 67), (1137, .union 1809 67), (419, .union 1809 1794), (976, .union 1810 408), (486, .union 1810 1553),
  (94, .union 1810 1558), (3311, .union 1812 67), (1170, .union 1813 67), (1426, .union 1814 67), (3311, .union 1816 67),
  (1170, .union 1817 67), (1170, .union 1818 67), (3245, .union 1820 67), (1138, .union 1821 67), (1768, .union 1822 67),
  (725, .union 1856 67), (584, .union 1856 1562), (862, .union 1860 67), (138, .union 1860 348), (184, .union 1864 67),
  (39, .union 1864 401), (778, .union 1864 1562), (513, .union 1868 67), (602, .union 1872 67), (398, .union 1872 158),
  (513, .union 1876 67), (513, .union 1880 67), (3164, .union 1920 67), (462, .union 1921 67), (55, .union 1921 158),
  (812, .union 1921 456), (184, .union 1921 1736), (1374, .union 1922 67), (138, .union 1922 1553), (3267, .union 1924 67),
  (1643, .union 1925 67), (1118, .union 1926 67), (3267, .union 1928 67), (1118, .union 1929 67), (1643, .union 1930 67),
  (3193, .union 1932 67), (546, .union 1933 67), (683, .union 1934 67), (3267, .union 1936 67), (1118, .union 1937 67),
  (1118, .union 1938 67), (4977, .union 1940 67), (546, .union 1941 67), (2632, .union 1942 67), (3193, .union 1944 67),
  (1176, .union 1945 67), (1522, .union 1946 67), (44, .union 1948 31), (203, .union 1948 142), (203, .union 1948 157),
  (304, .union 1948 194), (304, .union 1948 259), (1062, .union 1948 348), (455, .union 1948 387), (364, .union 1948 1539),
  (751, .union 1984 154), (205, .union 1984 394), (461, .union 1988 67), (461, .union 1992 67), (785, .union 1996 67),
  (461, .union 2000 67), (1039, .union 2016 67), (455, .union 2020 67), (455, .union 2024 67), (455, .union 2032 67),
  (11000, .known 2047), (5715, .known 2046), (5715, .known 2045), (9067, .known 2043), (9067, .known 2039),
  (9067, .known 2031), (10000, .known 2015), (266600, .fixed 67 true), (1921, .fixed 133 false), (1921, .fixed 134 false),
  (1921, .fixed 137 false), (1921, .fixed 138 false), (1921, .fixed 145 false), (1921, .fixed 146 false), (1921, .fixed 261 false),
  (1921, .fixed 262 false), (1921, .fixed 265 false), (1921, .fixed 266 false), (1921, .fixed 273 false), (1921, .fixed 274 false),
  (1949, .fixed 13 false), (1949, .fixed 14 false), (1949, .fixed 21 false), (1949, .fixed 22 false), (1949, .fixed 25 false),
  (1949, .fixed 26 false), (478, .fixed 69 false), (478, .fixed 70 false), (478, .fixed 73 false), (478, .fixed 74 false),
  (478, .fixed 81 false), (478, .fixed 82 false), (3039, .fixed 140 false), (3039, .fixed 148 false), (3039, .fixed 152 false),
  (3039, .fixed 268 false), (3039, .fixed 276 false), (3039, .fixed 280 false)]

def sixTree12Node20 : ShapeUnsat 11 sixTree12Shape sixTree12Fix20 :=
  .leaf sixTree12Combo20 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix20
    sixTree12Combo20 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node20

end UnionClosedBoundary.FiniteMask
