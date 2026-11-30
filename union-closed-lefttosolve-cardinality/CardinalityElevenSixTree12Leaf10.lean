import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo10 : ShapeLPCombo 11 := [
  (129, .score 0), (136, .score 1), (136, .score 2), (62, .score 3), (62, .score 4),
  (180, .score 6), (84, .score 7), (84, .score 8), (129, .score 9), (618, .union 71 23),
  (1513, .union 71 27), (632, .union 71 29), (443, .union 75 71), (443, .union 77 71), (175, .union 78 71),
  (443, .union 83 71), (228, .union 89 85), (323, .union 90 30), (645, .union 135 71), (1312, .union 141 71),
  (1043, .union 142 71), (206, .union 142 78), (1312, .union 147 71), (1124, .union 149 71), (354, .union 153 30),
  (705, .union 153 71), (389, .union 153 90), (246, .union 154 31), (1048, .union 154 92), (1593, .union 156 71),
  (242, .union 195 71), (242, .union 197 71), (179, .union 198 71), (81, .union 202 71), (483, .union 204 201),
  (364, .union 204 202), (516, .union 212 154), (1513, .union 216 71), (323, .union 217 157), (645, .union 263 71),
  (1213, .union 269 71), (1224, .union 270 71), (1312, .union 275 71), (1779, .union 281 71), (1916, .union 282 71),
  (354, .union 283 30), (646, .union 284 210), (537, .union 285 278), (246, .union 286 220), (242, .union 323 71),
  (242, .union 325 71), (179, .union 326 71), (492, .union 330 267), (909, .union 337 71), (215, .union 338 85),
  (380, .union 338 86), (116, .union 344 71), (323, .union 345 156), (106, .union 346 154), (140, .union 346 155),
  (883, .union 389 89), (1048, .union 390 71), (1715, .union 394 71), (382, .union 395 71), (187, .union 395 149),
  (1715, .union 396 71), (259, .union 398 71), (1778, .union 401 71), (1112, .union 402 71), (603, .union 402 277),
  (1257, .union 404 71), (2141, .union 408 71), (218, .union 408 283), (1385, .union 409 71), (1308, .union 410 71),
  (979, .union 412 71), (708, .union 449 71), (645, .union 450 71), (327, .union 452 71), (77, .union 457 71),
  (127, .union 472 29), (94, .union 472 218), (74, .union 472 278), (1866, .union 480 71), (754, .union 481 71),
  (604, .union 482 71), (1492, .union 488 71), (1492, .union 496 71), (873, .union 504 71), (99, .union 1539 269),
  (73, .union 1539 482), (677, .union 1539 484), (673, .union 1541 15), (330, .union 1541 212), (88, .union 1542 393),
  (1312, .union 1542 464), (1698, .union 1545 71), (432, .union 1545 397), (312, .union 1546 284), (909, .union 1546 329),
  (846, .union 1546 332), (354, .union 1547 330), (400, .union 1547 404), (425, .union 1548 286), (250, .union 1548 338),
  (755, .union 1548 393), (569, .union 1548 405), (1000, .union 1549 71), (1492, .union 1553 71), (638, .union 1553 278),
  (909, .union 1554 209), (846, .union 1554 340), (255, .union 1554 403), (57, .union 1554 404), (2067, .union 1556 71),
  (315, .union 1557 403), (317, .union 1557 452), (368, .union 1557 472), (137, .union 1558 397), (492, .union 1558 406),
  (2734, .union 1560 71), (1613, .union 1561 71), (203, .union 1561 1558), (1312, .union 1562 456), (427, .union 1562 1541),
  (663, .union 1564 71), (228, .union 1564 389), (234, .union 1564 398), (614, .union 1564 1539), (200, .union 1566 281),
  (1060, .union 1601 71), (1158, .union 1605 71), (431, .union 1610 71), (431, .union 1612 71), (1312, .union 1616 139),
  (200, .union 1616 210), (152, .union 1616 472), (427, .union 1617 201), (140, .union 1618 284), (291, .union 1618 1563),
  (152, .union 1620 218), (278, .union 1620 285), (137, .union 1624 71), (818, .union 1624 284), (291, .union 1624 1565),
  (1158, .union 1665 150), (199, .union 1665 267), (443, .union 1665 344), (228, .union 1666 23), (91, .union 1666 150),
  (621, .union 1666 267), (516, .union 1666 393), (410, .union 1666 1608), (291, .union 1667 387), (1622, .union 1668 71),
  (243, .union 1668 283), (754, .union 1669 29), (548, .union 1670 71), (129, .union 1670 1665), (2270, .union 1672 71),
  (263, .union 1672 202), (1569, .union 1673 71), (196, .union 1674 71), (709, .union 1674 277), (1492, .union 1676 71),
  (2533, .union 1680 71), (1502, .union 1681 71), (67, .union 1681 286), (420, .union 1682 30), (138, .union 1682 202),
  (585, .union 1682 387), (1492, .union 1684 71), (2308, .union 1688 71), (964, .union 1689 71), (1463, .union 1728 71),
  (262, .union 1729 71), (463, .union 1736 1667), (587, .union 1744 1674), (997, .union 1793 1604), (582, .union 1793 1608),
  (350, .union 1793 1682), (561, .union 1794 344), (34, .union 1794 1541), (91, .union 1794 1558), (508, .union 1794 1609),
  (754, .union 1795 71), (1168, .union 1796 71), (25, .union 1796 270), (673, .union 1796 1608), (176, .union 1797 344),
  (22, .union 1797 408), (555, .union 1797 1550), (677, .union 1798 71), (2533, .union 1800 71), (1234, .union 1801 71),
  (336, .union 1801 90), (1189, .union 1802 71), (303, .union 1802 153), (572, .union 1804 71), (185, .union 1804 1543),
  (736, .union 1804 1602), (2533, .union 1808 71), (1502, .union 1809 71), (67, .union 1809 1548), (1492, .union 1810 71),
  (173, .union 1812 15), (185, .union 1812 1730), (185, .union 1812 1732), (537, .union 1812 1736), (413, .union 1812 1744),
  (2308, .union 1816 71), (964, .union 1817 71), (873, .union 1818 71), (235, .union 1820 387), (270, .union 1820 393),
  (368, .union 1820 1550), (666, .union 1856 71), (305, .union 1856 155), (492, .union 1856 157), (262, .union 1857 71),
  (185, .union 1858 71), (185, .union 1860 71), (246, .union 1864 1547), (81, .union 1864 1617), (673, .union 1864 1794),
  (738, .union 1872 158), (262, .union 1872 1602), (291, .union 1880 71), (2331, .union 1920 71), (1323, .union 1921 71),
  (1246, .union 1922 71), (253, .union 1924 71), (228, .union 1924 153), (371, .union 1924 155), (246, .union 1924 348),
  (148, .union 1924 393), (2062, .union 1928 71), (673, .union 1929 71), (582, .union 1930 71), (582, .union 1932 71),
  (2062, .union 1936 71), (673, .union 1937 71), (582, .union 1938 71), (582, .union 1940 71), (217, .union 1944 344),
  (329, .union 1944 412), (1000, .union 1944 1555), (754, .union 1984 71), (800, .union 2016 71), (11000, .known 2047),
  (7298, .known 2046), (7151, .known 2045), (7151, .known 2043), (8708, .known 2039), (8708, .known 2031),
  (10000, .known 2015), (887, .fixed 67 false), (887, .fixed 69 false), (838, .fixed 70 false), (1406, .fixed 73 false),
  (1357, .fixed 74 false), (1357, .fixed 76 false), (1406, .fixed 81 false), (1357, .fixed 82 false), (1357, .fixed 84 false),
  (1876, .fixed 88 false), (1562, .fixed 131 false), (1562, .fixed 133 false), (1513, .fixed 134 false), (2081, .fixed 137 false),
  (2032, .fixed 138 false), (2032, .fixed 140 false), (2081, .fixed 145 false), (2032, .fixed 146 false), (2032, .fixed 148 false),
  (2551, .fixed 152 false), (1562, .fixed 259 false), (1562, .fixed 261 false), (1513, .fixed 262 false), (2081, .fixed 265 false),
  (2032, .fixed 266 false), (2032, .fixed 268 false), (2081, .fixed 273 false), (2032, .fixed 274 false), (2032, .fixed 276 false),
  (2551, .fixed 280 false), (1249, .fixed 193 false), (1200, .fixed 194 false), (1200, .fixed 196 false), (1719, .fixed 200 false),
  (1719, .fixed 208 false), (1249, .fixed 321 false), (1200, .fixed 322 false), (1200, .fixed 324 false), (1719, .fixed 328 false),
  (1719, .fixed 336 false), (1924, .fixed 385 false), (1876, .fixed 386 false), (1876, .fixed 388 false), (2394, .fixed 392 false),
  (2394, .fixed 400 false), (1200, .fixed 7 false), (1719, .fixed 11 false), (1719, .fixed 13 false), (1670, .fixed 14 false),
  (1719, .fixed 19 false), (1719, .fixed 21 false), (1670, .fixed 22 false), (2238, .fixed 25 false), (2189, .fixed 26 false),
  (2189, .fixed 28 false), (2199, .fixed 1537 false), (2150, .fixed 1538 false), (2150, .fixed 1540 false), (2669, .fixed 1544 false),
  (2669, .fixed 1552 false), (1836, .fixed 1600 false), (2512, .fixed 1664 false), (2512, .fixed 1792 false), (1562, .fixed 448 false),
  (114768, .fixed 71 true)]

def sixTree12Node10 : ShapeUnsat 11 sixTree12Shape sixTree12Fix10 :=
  .leaf sixTree12Combo10 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix10
    sixTree12Combo10 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node10

end UnionClosedBoundary.FiniteMask
