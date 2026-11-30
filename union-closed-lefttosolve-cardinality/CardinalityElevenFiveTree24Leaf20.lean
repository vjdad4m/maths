import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo20 : ShapeLPCombo 11 := [
  (201, .score 0), (42, .score 1), (42, .score 2), (42, .score 3), (225, .score 5),
  (245, .score 6), (42, .score 7), (49, .score 8), (109, .score 9), (90, .union 46 15),
  (1998, .union 97 7), (1998, .union 97 11), (1998, .union 97 13), (3108, .union 97 14), (324, .union 97 39),
  (106, .union 97 43), (324, .union 97 45), (218, .union 97 75), (280, .union 97 78), (408, .union 98 97),
  (408, .union 100 97), (408, .union 104 97), (1561, .union 135 97), (1561, .union 139 97), (1651, .union 141 97),
  (3471, .union 142 97), (440, .union 161 97), (400, .union 163 97), (400, .union 165 97), (1826, .union 166 97),
  (400, .union 169 97), (1826, .union 170 97), (1736, .union 172 97), (90, .union 172 141), (578, .union 193 97),
  (218, .union 195 97), (218, .union 197 97), (218, .union 201 97), (1152, .union 206 97), (408, .union 224 97),
  (1982, .union 263 97), (1101, .union 267 97), (1326, .union 269 97), (3147, .union 270 97), (671, .union 289 97),
  (338, .union 291 97), (338, .union 293 97), (538, .union 294 97), (149, .union 294 202), (338, .union 297 97),
  (863, .union 298 97), (1090, .union 300 97), (1578, .union 302 97), (530, .union 321 97), (156, .union 323 97),
  (156, .union 325 97), (956, .union 326 97), (262, .union 326 267), (156, .union 329 97), (1513, .union 330 97),
  (1061, .union 332 97), (287, .union 352 97), (425, .union 385 204), (839, .union 385 298), (3060, .union 386 97),
  (1091, .union 387 202), (562, .union 387 300), (3060, .union 388 97), (3409, .union 390 97), (141, .union 391 206),
  (3060, .union 392 97), (851, .union 393 174), (3409, .union 394 97), (1090, .union 395 97), (3409, .union 396 97),
  (1316, .union 397 97), (3588, .union 398 97), (1165, .union 399 97), (758, .union 416 97), (336, .union 416 198),
  (522, .union 416 332), (165, .union 416 387), (417, .union 418 97), (3, .union 418 326), (417, .union 420 97),
  (929, .union 422 97), (113, .union 422 267), (537, .union 422 391), (227, .union 426 97), (70, .union 426 330),
  (156, .union 426 389), (1222, .union 430 97), (1640, .union 448 97), (250, .union 450 294), (1231, .union 450 428),
  (828, .union 452 294), (654, .union 452 420), (101, .union 452 424), (968, .union 454 46), (388, .union 454 97),
  (417, .union 456 97), (1054, .union 456 271), (112, .union 456 300), (10, .union 458 385), (1346, .union 458 418),
  (676, .union 460 385), (680, .union 460 420), (169, .union 462 97), (791, .union 462 271), (1814, .union 1537 97),
  (15, .union 1537 420), (2939, .union 1538 97), (163, .union 1539 202), (1663, .union 1539 424), (1747, .union 1540 97),
  (1192, .union 1540 334), (242, .union 1541 202), (1219, .union 1541 204), (262, .union 1541 270), (3253, .union 1542 97),
  (345, .union 1543 97), (1309, .union 1543 198), (2939, .union 1544 97), (1826, .union 1545 389), (3253, .union 1546 97),
  (567, .union 1547 97), (3253, .union 1548 97), (628, .union 1549 97), (3397, .union 1550 97), (1311, .union 1551 97),
  (198, .union 1568 97), (657, .union 1568 269), (763, .union 1570 97), (1609, .union 1572 97), (1388, .union 1574 97),
  (567, .union 1576 97), (483, .union 1576 135), (997, .union 1582 97), (576, .union 1600 97), (302, .union 1602 141),
  (992, .union 1602 1547), (346, .union 1604 97), (1080, .union 1604 1578), (229, .union 1606 1576), (197, .union 1608 97),
  (845, .union 1608 1570), (1165, .union 1610 97), (1105, .union 1612 97), (61, .union 1612 1578), (734, .union 1614 97),
  (2939, .union 1664 97), (763, .union 1665 97), (132, .union 1665 1602), (546, .union 1665 1606), (385, .union 1665 1608),
  (3253, .union 1666 97), (345, .union 1667 97), (504, .union 1667 391), (805, .union 1667 1568), (3253, .union 1668 97),
  (405, .union 1669 97), (138, .union 1669 206), (390, .union 1669 1606), (3397, .union 1670 97), (1311, .union 1671 97),
  (768, .union 1672 46), (2485, .union 1672 97), (247, .union 1673 1578), (942, .union 1673 1600), (3397, .union 1674 97),
  (1311, .union 1675 97), (3397, .union 1676 97), (1311, .union 1677 97), (3372, .union 1678 97), (799, .union 1679 97),
  (1609, .union 1696 15), (1388, .union 1698 97), (1327, .union 1700 97), (60, .union 1700 1547), (997, .union 1702 97),
  (1335, .union 1704 97), (52, .union 1704 426), (997, .union 1706 97), (997, .union 1708 97), (1204, .union 1710 97),
  (371, .union 1728 399), (1026, .union 1728 1549), (803, .union 1730 174), (362, .union 1730 326), (1132, .union 1732 393),
  (34, .union 1732 1547), (734, .union 1734 97), (1165, .union 1736 97), (734, .union 1738 97), (734, .union 1740 97),
  (133, .union 1742 97), (2891, .union 1792 97), (1388, .union 1793 1580), (3191, .union 1794 97), (1578, .union 1795 97),
  (3191, .union 1796 97), (1073, .union 1797 426), (3322, .union 1798 97), (1222, .union 1799 97), (3191, .union 1800 97),
  (1248, .union 1801 97), (330, .union 1801 1576), (3322, .union 1802 97), (1222, .union 1803 97), (3322, .union 1804 97),
  (1222, .union 1805 97), (3283, .union 1806 97), (958, .union 1807 97), (345, .union 1824 15), (483, .union 1824 139),
  (719, .union 1824 1669), (755, .union 1826 395), (528, .union 1826 397), (30, .union 1826 1728), (807, .union 1828 97),
  (506, .union 1828 267), (908, .union 1830 97), (649, .union 1832 97), (664, .union 1832 391), (908, .union 1834 97),
  (908, .union 1836 97), (333, .union 1838 97), (900, .union 1856 97), (465, .union 1856 1673), (318, .union 1858 97),
  (164, .union 1858 387), (102, .union 1858 450), (505, .union 1858 1797), (1090, .union 1860 97), (645, .union 1862 97),
  (610, .union 1864 78), (103, .union 1864 1541), (377, .union 1864 1793), (645, .union 1866 97), (645, .union 1868 97),
  (1832, .union 1870 97), (3191, .union 1920 97), (1578, .union 1921 97), (3322, .union 1922 97), (1222, .union 1923 97),
  (3322, .union 1924 97), (1222, .union 1925 97), (3283, .union 1926 97), (1200, .union 1927 97), (3322, .union 1928 97),
  (1222, .union 1929 97), (3283, .union 1930 97), (696, .union 1931 97), (3283, .union 1932 97), (2522, .union 1933 97),
  (76, .union 1934 39), (293, .union 1934 43), (76, .union 1934 45), (218, .union 1934 71), (218, .union 1934 77),
  (755, .union 1934 78), (279, .union 1934 161), (63, .union 1934 298), (74, .union 1934 352), (338, .union 1934 417),
  (348, .union 1934 428), (156, .union 1934 449), (182, .union 1934 1569), (318, .union 1952 97), (830, .union 1952 143),
  (164, .union 1952 334), (908, .union 1954 97), (908, .union 1956 97), (333, .union 1958 97), (908, .union 1960 97),
  (386, .union 1962 97), (333, .union 1964 97), (1090, .union 1984 143), (747, .union 1986 97), (645, .union 1988 97),
  (392, .union 1990 97), (645, .union 1992 97), (30, .union 1994 97), (30, .union 1996 97), (11000, .known 2047),
  (5779, .known 2046), (9108, .known 2045), (9108, .known 2043), (9108, .known 2039), (10000, .known 2031),
  (719, .fixed 35 false), (719, .fixed 37 false), (1829, .fixed 38 false), (719, .fixed 41 false), (1829, .fixed 42 false),
  (1829, .fixed 44 false), (578, .fixed 67 false), (578, .fixed 69 false), (1687, .fixed 70 false), (578, .fixed 73 false),
  (1687, .fixed 74 false), (1687, .fixed 76 false), (1998, .fixed 131 false), (1998, .fixed 133 false), (3108, .fixed 134 false),
  (1998, .fixed 137 false), (3108, .fixed 138 false), (3108, .fixed 140 false), (1950, .fixed 259 false), (1950, .fixed 261 false),
  (3060, .fixed 262 false), (1950, .fixed 265 false), (3060, .fixed 266 false), (3060, .fixed 268 false), (243201, .fixed 97 true),
  (1829, .fixed 162 false), (1829, .fixed 164 false), (1829, .fixed 168 false), (1687, .fixed 194 false), (1687, .fixed 196 false),
  (1687, .fixed 200 false), (1781, .fixed 290 false), (1781, .fixed 292 false), (1781, .fixed 296 false), (1640, .fixed 322 false),
  (1640, .fixed 324 false), (1640, .fixed 328 false)]

def fiveTree24Node20 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix20 :=
  .leaf fiveTree24Combo20 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix20
    fiveTree24Combo20 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node20

end UnionClosedBoundary.FiniteMask
