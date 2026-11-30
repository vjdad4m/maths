import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo15 : ShapeLPCombo 11 := [
  (19, .score 0), (5, .score 1), (5, .score 2), (5, .score 3), (5, .score 4),
  (23, .score 6), (24, .score 7), (5, .score 8), (10, .score 9), (19, .union 86 23),
  (19, .union 90 27), (94, .union 90 29), (19, .union 92 29), (19, .union 141 27), (89, .union 142 86),
  (20, .union 147 14), (80, .union 150 27), (73, .union 156 78), (77, .union 156 92), (198, .union 193 7),
  (198, .union 193 11), (198, .union 193 13), (279, .union 193 14), (198, .union 193 19), (198, .union 193 21),
  (299, .union 193 22), (198, .union 193 25), (298, .union 193 26), (299, .union 193 28), (166, .union 193 30),
  (177, .union 193 31), (37, .union 193 71), (37, .union 193 75), (37, .union 193 77), (70, .union 193 78),
  (37, .union 193 83), (37, .union 193 85), (50, .union 193 86), (37, .union 193 89), (51, .union 193 92),
  (140, .union 193 94), (1, .union 193 149), (1, .union 193 153), (51, .union 193 154), (37, .union 194 193),
  (37, .union 196 193), (37, .union 200 193), (140, .union 208 193), (197, .union 263 193), (197, .union 267 193),
  (34, .union 269 193), (224, .union 270 193), (197, .union 275 193), (74, .union 277 193), (327, .union 278 193),
  (156, .union 279 193), (74, .union 281 193), (327, .union 282 193), (37, .union 283 193), (327, .union 284 193),
  (55, .union 285 150), (336, .union 286 193), (137, .union 287 193), (73, .union 321 193), (175, .union 322 193),
  (175, .union 324 193), (9, .union 325 193), (94, .union 326 23), (3, .union 326 193), (19, .union 326 323),
  (175, .union 328 193), (37, .union 329 193), (62, .union 330 142), (3, .union 330 193), (167, .union 332 193),
  (140, .union 334 193), (175, .union 336 193), (37, .union 337 193), (153, .union 338 193), (167, .union 340 193),
  (127, .union 344 193), (140, .union 348 193), (94, .union 350 193), (30, .union 385 193), (60, .union 386 193),
  (64, .union 386 277), (34, .union 388 23), (53, .union 388 193), (150, .union 390 193), (5, .union 392 193),
  (40, .union 392 281), (69, .union 392 342), (19, .union 393 193), (150, .union 394 193), (150, .union 396 193),
  (119, .union 398 193), (32, .union 400 15), (130, .union 402 269), (20, .union 402 279), (109, .union 404 193),
  (40, .union 404 277), (150, .union 408 193), (119, .union 410 193), (18, .union 412 193), (69, .union 414 193),
  (37, .union 448 193), (33, .union 480 193), (299, .union 1538 193), (78, .union 1539 270), (299, .union 1540 193),
  (15, .union 1541 150), (251, .union 1542 193), (159, .union 1543 193), (140, .union 1544 271), (15, .union 1544 338),
  (140, .union 1544 346), (4, .union 1544 400), (10, .union 1545 86), (137, .union 1545 193), (50, .union 1545 342),
  (327, .union 1546 193), (124, .union 1547 193), (52, .union 1547 326), (327, .union 1548 193), (25, .union 1549 270),
  (119, .union 1549 406), (336, .union 1550 193), (137, .union 1551 193), (299, .union 1552 193), (99, .union 1553 154),
  (51, .union 1553 193), (46, .union 1553 392), (327, .union 1554 193), (37, .union 1555 193), (101, .union 1555 412),
  (327, .union 1556 193), (21, .union 1557 193), (102, .union 1557 330), (34, .union 1557 388), (336, .union 1558 193),
  (137, .union 1559 193), (327, .union 1560 193), (161, .union 1561 30), (15, .union 1561 193), (336, .union 1562 193),
  (137, .union 1563 193), (335, .union 1564 193), (136, .union 1565 193), (325, .union 1566 193), (239, .union 1567 193),
  (175, .union 1600 193), (40, .union 1602 388), (82, .union 1602 400), (50, .union 1604 23), (51, .union 1604 193),
  (73, .union 1606 193), (167, .union 1608 193), (140, .union 1610 1541), (84, .union 1612 193), (43, .union 1612 400),
  (94, .union 1614 193), (83, .union 1616 29), (4, .union 1616 92), (80, .union 1616 285), (82, .union 1618 281),
  (41, .union 1618 285), (18, .union 1618 1543), (136, .union 1620 193), (94, .union 1622 193), (24, .union 1624 193),
  (94, .union 1626 193), (97, .union 1628 193), (82, .union 1664 193), (50, .union 1666 193), (32, .union 1666 1541),
  (67, .union 1666 1606), (113, .union 1668 15), (16, .union 1668 92), (86, .union 1670 1537), (33, .union 1670 1624),
  (2, .union 1672 27), (47, .union 1672 193), (32, .union 1674 193), (73, .union 1676 193), (45, .union 1676 1602),
  (69, .union 1678 193), (22, .union 1680 344), (119, .union 1680 1539), (8, .union 1680 1541), (119, .union 1682 193),
  (111, .union 1684 1537), (69, .union 1686 193), (119, .union 1688 193), (69, .union 1690 193), (69, .union 1692 193),
  (21, .union 1729 342), (18, .union 1792 149), (36, .union 1792 271), (140, .union 1792 283), (30, .union 1792 385),
  (20, .union 1792 387), (19, .union 1792 389), (19, .union 1792 401), (9, .union 1792 1601), (4, .union 1792 1612),
  (4, .union 1792 1620), (9, .union 1793 1612), (87, .union 1793 1674), (327, .union 1794 193), (156, .union 1795 193),
  (20, .union 1795 1668), (327, .union 1796 193), (139, .union 1797 193), (37, .union 1797 1604), (336, .union 1798 193),
  (137, .union 1799 193), (326, .union 1800 193), (1, .union 1800 1684), (158, .union 1801 193), (18, .union 1801 1604),
  (336, .union 1802 193), (137, .union 1803 193), (335, .union 1804 193), (136, .union 1805 193), (325, .union 1806 193),
  (358, .union 1807 193), (1, .union 1808 26), (326, .union 1808 193), (76, .union 1809 1542), (336, .union 1810 193),
  (137, .union 1811 193), (335, .union 1812 193), (136, .union 1813 193), (325, .union 1814 193), (154, .union 1815 193),
  (335, .union 1816 193), (136, .union 1817 193), (326, .union 1818 193), (218, .union 1819 193), (324, .union 1820 193),
  (77, .union 1821 193), (55, .union 1822 90), (20, .union 1822 135), (20, .union 1822 139), (18, .union 1822 153),
  (3, .union 1822 158), (18, .union 1822 323), (28, .union 1822 325), (1, .union 1822 330), (27, .union 1822 1601),
  (79, .union 1822 1664), (19, .union 1822 1665), (7, .union 1822 1684), (167, .union 1856 193), (24, .union 1858 78),
  (116, .union 1858 158), (51, .union 1860 15), (33, .union 1860 269), (37, .union 1860 386), (18, .union 1860 1557),
  (94, .union 1862 193), (39, .union 1864 1555), (101, .union 1864 1672), (94, .union 1866 193), (97, .union 1868 193),
  (53, .union 1870 193), (140, .union 1872 193), (94, .union 1874 193), (97, .union 1876 193), (94, .union 1880 193),
  (184, .union 1882 193), (150, .union 1920 193), (78, .union 1922 27), (31, .union 1922 1549), (10, .union 1922 1604),
  (19, .union 1924 193), (100, .union 1924 1793), (69, .union 1926 193), (17, .union 1928 277), (18, .union 1928 344),
  (83, .union 1928 1624), (69, .union 1930 193), (69, .union 1932 193), (19, .union 1936 193), (100, .union 1936 1809),
  (69, .union 1938 193), (69, .union 1940 193), (72, .union 1944 193), (1100, .known 2047), (595, .known 2046),
  (900, .known 2045), (899, .known 2043), (899, .known 2039), (899, .known 2031), (1000, .known 2015),
  (74, .fixed 67 false), (73, .fixed 69 false), (175, .fixed 70 false), (73, .fixed 73 false), (175, .fixed 74 false),
  (175, .fixed 76 false), (73, .fixed 81 false), (175, .fixed 82 false), (175, .fixed 84 false), (175, .fixed 88 false),
  (60, .fixed 131 false), (60, .fixed 133 false), (162, .fixed 134 false), (60, .fixed 137 false), (162, .fixed 138 false),
  (161, .fixed 140 false), (60, .fixed 145 false), (162, .fixed 146 false), (161, .fixed 148 false), (161, .fixed 152 false),
  (198, .fixed 259 false), (198, .fixed 261 false), (299, .fixed 262 false), (198, .fixed 265 false), (299, .fixed 266 false),
  (299, .fixed 268 false), (198, .fixed 273 false), (299, .fixed 274 false), (299, .fixed 276 false), (299, .fixed 280 false),
  (25457, .fixed 193 true)]

def sixTree12Node15 : ShapeUnsat 11 sixTree12Shape sixTree12Fix15 :=
  .leaf sixTree12Combo15 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix15
    sixTree12Combo15 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node15

end UnionClosedBoundary.FiniteMask
