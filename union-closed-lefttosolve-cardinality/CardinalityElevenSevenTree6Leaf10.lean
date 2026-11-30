import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo10 : ShapeLPCombo 11 := [
  (135, .score 0), (135, .score 1), (135, .score 2), (55, .score 3), (55, .score 4),
  (55, .score 5), (196, .score 7), (104, .score 8), (128, .score 9), (94, .union 46 31),
  (120, .union 47 29), (219, .union 61 59), (318, .union 135 15), (622, .union 135 23), (494, .union 135 29),
  (1545, .union 135 30), (223, .union 135 31), (622, .union 135 39), (786, .union 135 43), (1475, .union 135 46),
  (375, .union 135 51), (1569, .union 135 53), (317, .union 135 55), (775, .union 135 58), (982, .union 135 59),
  (1756, .union 135 60), (304, .union 139 135), (304, .union 141 135), (304, .union 142 135), (304, .union 147 135),
  (304, .union 149 135), (346, .union 154 153), (346, .union 156 153), (304, .union 163 135), (304, .union 166 135),
  (160, .union 178 156), (99, .union 178 169), (346, .union 180 177), (248, .union 186 177), (6, .union 267 135),
  (187, .union 267 153), (596, .union 269 62), (272, .union 269 180), (1129, .union 270 135), (593, .union 275 135),
  (536, .union 275 185), (1129, .union 278 135), (106, .union 281 54), (1746, .union 281 135), (1852, .union 282 135),
  (604, .union 283 62), (647, .union 284 135), (617, .union 285 184), (292, .union 286 45), (84, .union 291 154),
  (1129, .union 293 135), (1129, .union 294 135), (1852, .union 297 135), (1107, .union 298 135), (24, .union 299 58),
  (639, .union 299 135), (648, .union 301 135), (24, .union 302 30), (1072, .union 305 135), (1740, .union 306 135),
  (538, .union 310 57), (124, .union 310 135), (2576, .union 312 135), (810, .union 313 135), (884, .union 314 135),
  (1547, .union 316 135), (587, .union 393 135), (587, .union 394 135), (587, .union 396 135), (587, .union 401 135),
  (587, .union 404 135), (56, .union 408 54), (536, .union 417 60), (51, .union 417 135), (587, .union 418 135),
  (1310, .union 432 135), (76, .union 440 307), (1070, .union 449 27), (14, .union 449 135), (1083, .union 450 135),
  (1083, .union 452 135), (1806, .union 456 135), (206, .union 457 27), (400, .union 457 135), (606, .union 458 135),
  (606, .union 460 135), (1748, .union 464 135), (59, .union 464 283), (606, .union 465 135), (459, .union 466 135),
  (148, .union 466 153), (606, .union 468 135), (1490, .union 472 135), (1806, .union 480 135), (606, .union 481 135),
  (206, .union 482 58), (400, .union 482 135), (606, .union 484 135), (1490, .union 488 135), (1490, .union 496 135),
  (954, .union 504 135), (1405, .union 1539 300), (959, .union 1541 284), (1129, .union 1542 277), (116, .union 1543 57),
  (2128, .union 1545 135), (204, .union 1546 156), (1027, .union 1546 172), (278, .union 1546 177), (619, .union 1546 178),
  (307, .union 1547 308), (1658, .union 1548 135), (304, .union 1548 150), (167, .union 1548 169), (261, .union 1549 269),
  (2, .union 1549 298), (737, .union 1549 313), (105, .union 1550 29), (127, .union 1550 54), (224, .union 1553 23),
  (113, .union 1553 306), (1310, .union 1553 424), (2030, .union 1554 135), (406, .union 1555 263), (103, .union 1555 307),
  (1419, .union 1556 135), (709, .union 1556 305), (246, .union 1557 284), (424, .union 1557 309), (141, .union 1558 61),
  (397, .union 1558 302), (2851, .union 1560 135), (969, .union 1561 135), (506, .union 1561 1550), (1475, .union 1562 135),
  (366, .union 1564 51), (1027, .union 1564 170), (490, .union 1564 1555), (276, .union 1565 1542), (98, .union 1565 1554),
  (51, .union 1566 178), (324, .union 1566 408), (743, .union 1569 298), (15, .union 1569 301), (587, .union 1569 402),
  (1799, .union 1570 135), (329, .union 1570 1557), (1000, .union 1571 135), (987, .union 1572 135), (1070, .union 1572 184),
  (71, .union 1572 305), (407, .union 1573 300), (593, .union 1573 408), (224, .union 1574 39), (98, .union 1574 178),
  (232, .union 1574 188), (446, .union 1574 1541), (166, .union 1576 51), (472, .union 1576 61), (304, .union 1576 165),
  (155, .union 1576 177), (484, .union 1576 307), (808, .union 1576 440), (528, .union 1577 15), (226, .union 1577 58),
  (813, .union 1577 135), (316, .union 1577 156), (1884, .union 1578 135), (374, .union 1579 135), (1475, .union 1580 135),
  (374, .union 1581 135), (374, .union 1582 135), (2851, .union 1584 135), (1884, .union 1585 135), (79, .union 1586 57),
  (238, .union 1587 309), (409, .union 1588 180), (936, .union 1588 267), (374, .union 1589 1586), (374, .union 1590 1563),
  (2768, .union 1592 135), (1419, .union 1593 135), (1419, .union 1594 135), (1419, .union 1596 135), (121, .union 1665 169),
  (742, .union 1665 291), (863, .union 1666 135), (863, .union 1668 45), (326, .union 1672 314), (409, .union 1672 1561),
  (409, .union 1672 1562), (409, .union 1672 1580), (33, .union 1672 1586), (337, .union 1673 408), (337, .union 1674 1588),
  (337, .union 1676 314), (1280, .union 1680 54), (306, .union 1680 188), (337, .union 1681 135), (337, .union 1682 1547),
  (337, .union 1684 57), (724, .union 1688 58), (45, .union 1688 285), (40, .union 1696 300), (1546, .union 1696 308),
  (136, .union 1698 1587), (201, .union 1698 1588), (337, .union 1700 58), (1221, .union 1704 57), (661, .union 1712 51),
  (560, .union 1712 135), (1688, .union 1793 135), (1404, .union 1794 135), (285, .union 1794 154), (462, .union 1795 1576),
  (1427, .union 1796 135), (261, .union 1796 1553), (462, .union 1797 1558), (242, .union 1798 302), (220, .union 1798 1553),
  (2412, .union 1800 135), (1346, .union 1801 135), (1283, .union 1802 135), (63, .union 1802 184), (1085, .union 1804 135),
  (261, .union 1804 1550), (2412, .union 1808 135), (1346, .union 1809 135), (1346, .union 1810 135), (339, .union 1812 135),
  (303, .union 1812 291), (252, .union 1812 1586), (452, .union 1812 1688), (2230, .union 1816 135), (196, .union 1817 47),
  (587, .union 1817 420), (783, .union 1818 135), (783, .union 1820 135), (2412, .union 1824 135), (1022, .union 1825 135),
  (290, .union 1825 186), (1346, .union 1826 135), (1346, .union 1828 135), (2230, .union 1832 135), (783, .union 1833 135),
  (783, .union 1834 135), (783, .union 1836 1569), (2230, .union 1840 135), (415, .union 1841 45), (369, .union 1841 61),
  (783, .union 1842 135), (783, .union 1844 43), (850, .union 1848 29), (641, .union 1848 169), (337, .union 1848 1697),
  (1, .union 1920 185), (1145, .union 1920 1586), (312, .union 1928 154), (371, .union 1928 286), (683, .union 1936 135),
  (293, .union 1952 27), (356, .union 1952 1547), (34, .union 1952 1825), (1290, .union 1984 135), (717, .union 1992 135),
  (717, .union 2000 135), (717, .union 2016 135), (11000, .known 2047), (7155, .known 2046), (7155, .known 2045),
  (7155, .known 2043), (8842, .known 2039), (8842, .known 2031), (8842, .known 2015), (10000, .known 1983),
  (733, .fixed 131 false), (733, .fixed 133 false), (733, .fixed 134 false), (1296, .fixed 137 false), (1296, .fixed 138 false),
  (1296, .fixed 140 false), (1296, .fixed 145 false), (1296, .fixed 146 false), (1296, .fixed 148 false), (1858, .fixed 152 false),
  (1296, .fixed 161 false), (1296, .fixed 162 false), (1296, .fixed 164 false), (1858, .fixed 168 false), (1858, .fixed 176 false),
  (1375, .fixed 259 false), (1375, .fixed 261 false), (1375, .fixed 262 false), (1938, .fixed 265 false), (1938, .fixed 266 false),
  (1938, .fixed 268 false), (1938, .fixed 273 false), (1938, .fixed 274 false), (1938, .fixed 276 false), (2500, .fixed 280 false),
  (1938, .fixed 289 false), (1938, .fixed 290 false), (1938, .fixed 292 false), (2500, .fixed 296 false), (2500, .fixed 304 false),
  (1155, .fixed 7 false), (1718, .fixed 11 false), (1718, .fixed 13 false), (1718, .fixed 14 false), (1718, .fixed 19 false),
  (1718, .fixed 21 false), (1718, .fixed 22 false), (2280, .fixed 25 false), (2280, .fixed 26 false), (2280, .fixed 28 false),
  (1718, .fixed 35 false), (1718, .fixed 37 false), (1718, .fixed 38 false), (2280, .fixed 41 false), (2280, .fixed 42 false),
  (2280, .fixed 44 false), (2280, .fixed 49 false), (2280, .fixed 50 false), (2280, .fixed 52 false), (2842, .fixed 56 false),
  (954, .fixed 385 false), (954, .fixed 386 false), (954, .fixed 388 false), (1516, .fixed 392 false), (1516, .fixed 400 false),
  (1516, .fixed 416 false), (2152, .fixed 1537 false), (2152, .fixed 1538 false), (2152, .fixed 1540 false), (2715, .fixed 1544 false),
  (2715, .fixed 1552 false), (2715, .fixed 1568 false), (1731, .fixed 1664 false), (2373, .fixed 1792 false), (1902, .fixed 448 false),
  (131581, .fixed 135 true)]

def sevenTree6Node10 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix10 :=
  .leaf sevenTree6Combo10 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix10
    sevenTree6Combo10 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node10

end UnionClosedBoundary.FiniteMask
