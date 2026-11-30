import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo7 : ShapeLPCombo 11 := [
  (76, .score 0), (76, .score 1), (76, .score 2), (76, .score 3), (235, .score 5),
  (158, .score 7), (152, .score 8), (152, .score 9), (1424, .union 135 57), (340, .union 139 60),
  (73, .union 172 15), (662, .union 177 142), (15, .union 179 57), (455, .union 263 141), (508, .union 267 143),
  (93, .union 267 180), (192, .union 304 143), (834, .union 306 15), (834, .union 308 15), (77, .union 309 307),
  (77, .union 310 15), (77, .union 313 62), (77, .union 314 169), (599, .union 387 58), (846, .union 390 60),
  (15, .union 395 181), (15, .union 395 185), (77, .union 398 316), (91, .union 432 263), (238, .union 448 143),
  (464, .union 452 15), (469, .union 452 139), (15, .union 455 188), (387, .union 456 51), (18, .union 459 61),
  (462, .union 460 51), (18, .union 461 395), (1087, .union 1539 54), (43, .union 1539 452), (1139, .union 1539 456),
  (320, .union 1541 312), (923, .union 1541 451), (886, .union 1541 454), (799, .union 1542 389), (37, .union 1542 454),
  (566, .union 1542 457), (91, .union 1542 480), (123, .union 1543 54), (870, .union 1543 448), (678, .union 1545 51),
  (332, .union 1545 53), (1096, .union 1545 304), (163, .union 1545 450), (108, .union 1546 54), (690, .union 1546 180),
  (247, .union 1546 387), (435, .union 1546 449), (711, .union 1546 450), (846, .union 1547 396), (923, .union 1547 458),
  (783, .union 1548 178), (834, .union 1548 305), (652, .union 1548 450), (783, .union 1549 184), (48, .union 1549 389),
  (846, .union 1550 394), (532, .union 1550 452), (1091, .union 1551 449), (432, .union 1568 448), (838, .union 1568 1543),
  (834, .union 1569 270), (834, .union 1570 269), (77, .union 1571 1549), (834, .union 1572 267), (77, .union 1573 1546),
  (77, .union 1574 267), (834, .union 1576 263), (77, .union 1578 263), (77, .union 1580 267), (755, .union 1584 269),
  (326, .union 1584 1550), (134, .union 1586 270), (132, .union 1592 263), (776, .union 1592 1542), (846, .union 1664 393),
  (487, .union 1664 453), (77, .union 1664 1577), (416, .union 1664 1585), (92, .union 1665 47), (323, .union 1665 1585),
  (908, .union 1665 1588), (846, .union 1666 45), (662, .union 1666 271), (923, .union 1667 1549), (621, .union 1668 270),
  (154, .union 1668 291), (154, .union 1668 297), (154, .union 1668 298), (436, .union 1668 453), (8, .union 1668 462),
  (98, .union 1669 46), (182, .union 1669 416), (287, .union 1669 448), (357, .union 1669 457), (58, .union 1670 53),
  (372, .union 1670 176), (18, .union 1671 1568), (846, .union 1672 39), (154, .union 1672 293), (3, .union 1672 455),
  (432, .union 1672 1584), (127, .union 1673 1550), (10, .union 1674 462), (139, .union 1674 1541), (773, .union 1674 1586),
  (18, .union 1675 54), (18, .union 1676 63), (121, .union 1676 177), (154, .union 1676 294), (462, .union 1676 460),
  (169, .union 1676 1585), (18, .union 1677 452), (927, .union 1792 58), (848, .union 1792 176), (91, .union 1792 1696),
  (748, .union 1793 46), (799, .union 1793 142), (29, .union 1793 176), (190, .union 1794 54), (114, .union 1794 135),
  (832, .union 1794 141), (441, .union 1794 1673), (338, .union 1795 271), (154, .union 1795 300), (493, .union 1795 1670),
  (846, .union 1796 43), (730, .union 1796 139), (356, .union 1797 1673), (923, .union 1798 59), (62, .union 1798 1665),
  (43, .union 1799 395), (712, .union 1800 53), (846, .union 1800 62), (18, .union 1800 1678), (424, .union 1801 53),
  (513, .union 1801 312), (48, .union 1801 1799), (264, .union 1802 55), (92, .union 1802 391), (629, .union 1802 1797),
  (80, .union 1804 57), (905, .union 1804 61), (91, .union 1805 1672), (91, .union 1806 1803), (141, .union 1824 1665),
  (31, .union 1840 172), (15, .union 1840 186), (15, .union 1840 398), (659, .union 1920 55), (174, .union 1920 141),
  (77, .union 1921 141), (77, .union 1922 142), (6, .union 1924 57), (27, .union 1924 169), (15, .union 1928 182),
  (17, .union 1928 1666), (44, .union 1928 1924), (340, .union 1984 60), (103, .union 1984 163), (103, .union 1984 165),
  (103, .union 1984 166), (103, .union 1984 170), (92, .union 1984 397), (62, .union 1984 1547), (11000, .known 2047),
  (8414, .known 2046), (8414, .known 2045), (8414, .known 2043), (8414, .known 2039), (10000, .known 2031),
  (10000, .known 1983), (1836, .fixed 131 false), (1836, .fixed 133 false), (1836, .fixed 134 false), (1836, .fixed 137 false),
  (1836, .fixed 138 false), (1836, .fixed 140 false), (1876, .fixed 259 false), (1876, .fixed 261 false), (1876, .fixed 262 false),
  (1876, .fixed 265 false), (1876, .fixed 266 false), (1876, .fixed 268 false), (720, .fixed 161 false), (720, .fixed 162 false),
  (720, .fixed 164 false), (720, .fixed 168 false), (759, .fixed 289 false), (759, .fixed 290 false), (759, .fixed 292 false),
  (759, .fixed 296 false), (1298, .fixed 35 false), (1298, .fixed 37 false), (1298, .fixed 38 false), (1298, .fixed 41 false),
  (1298, .fixed 42 false), (1298, .fixed 44 false), (2414, .fixed 7 false), (2414, .fixed 11 false), (2414, .fixed 13 false),
  (2414, .fixed 14 false), (1827, .fixed 49 false), (1827, .fixed 50 false), (1827, .fixed 52 false), (1827, .fixed 56 false),
  (1298, .fixed 385 false), (1298, .fixed 386 false), (1298, .fixed 388 false), (1298, .fixed 392 false), (2404, .fixed 1537 false),
  (2404, .fixed 1538 false), (2404, .fixed 1540 false), (2404, .fixed 1544 false)]

def sixTree16Node7 : ShapeUnsat 11 sixTree16Shape sixTree16Fix7 :=
  .leaf sixTree16Combo7 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix7
    sixTree16Combo7 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node7

end UnionClosedBoundary.FiniteMask
