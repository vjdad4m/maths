import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo11 : ShapeLPCombo 11 := [
  (5, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (29, .score 7), (26, .score 8), (11, .score 9), (31, .union 174 143),
  (300, .union 448 15), (299, .union 448 23), (299, .union 448 27), (300, .union 448 29), (298, .union 448 30),
  (293, .union 448 31), (299, .union 448 39), (299, .union 448 43), (300, .union 448 45), (298, .union 448 46),
  (293, .union 448 47), (298, .union 448 51), (299, .union 448 53), (296, .union 448 54), (292, .union 448 55),
  (299, .union 448 57), (296, .union 448 58), (292, .union 448 59), (298, .union 448 60), (293, .union 448 61),
  (290, .union 448 62), (263, .union 448 63), (87, .union 448 135), (117, .union 448 139), (88, .union 448 141),
  (86, .union 448 142), (86, .union 448 147), (87, .union 448 149), (123, .union 448 150), (87, .union 448 153),
  (85, .union 448 154), (33, .union 448 155), (86, .union 448 156), (86, .union 448 163), (117, .union 448 165),
  (87, .union 448 169), (85, .union 448 170), (120, .union 448 172), (12, .union 448 173), (120, .union 448 177),
  (30, .union 448 182), (33, .union 448 185), (30, .union 448 186), (31, .union 448 188), (117, .union 448 263),
  (117, .union 448 267), (118, .union 448 269), (115, .union 448 270), (60, .union 448 271), (115, .union 448 275),
  (117, .union 448 277), (114, .union 448 278), (64, .union 448 279), (117, .union 448 281), (114, .union 448 282),
  (31, .union 448 283), (115, .union 448 284), (60, .union 448 285), (67, .union 448 286), (115, .union 448 291),
  (117, .union 448 293), (237, .union 448 294), (64, .union 448 295), (117, .union 448 297), (114, .union 448 298),
  (64, .union 448 299), (115, .union 448 300), (48, .union 448 301), (67, .union 448 302), (115, .union 448 305),
  (113, .union 448 306), (67, .union 448 307), (114, .union 448 308), (64, .union 448 309), (41, .union 448 310),
  (237, .union 448 312), (31, .union 448 313), (41, .union 448 314), (36, .union 448 316), (299, .union 1539 448),
  (300, .union 1541 448), (298, .union 1542 448), (293, .union 1543 448), (300, .union 1545 448), (298, .union 1546 448),
  (293, .union 1547 448), (299, .union 1548 448), (295, .union 1549 448), (292, .union 1550 448), (265, .union 1551 448),
  (299, .union 1553 448), (291, .union 1554 448), (292, .union 1555 448), (298, .union 1556 448), (293, .union 1557 448),
  (290, .union 1558 448), (263, .union 1559 448), (298, .union 1560 448), (293, .union 1561 448), (290, .union 1562 448),
  (263, .union 1563 448), (292, .union 1564 448), (265, .union 1565 448), (261, .union 1566 448), (31, .union 1567 158),
  (33, .union 1567 171), (22, .union 1567 173), (85, .union 1567 184), (13, .union 1567 283), (25, .union 1567 314),
  (299, .union 1569 448), (296, .union 1570 448), (292, .union 1571 448), (298, .union 1572 448), (293, .union 1573 448),
  (290, .union 1574 448), (263, .union 1575 448), (298, .union 1576 448), (293, .union 1577 448), (290, .union 1578 448),
  (263, .union 1579 448), (292, .union 1580 448), (265, .union 1581 448), (261, .union 1582 448), (33, .union 1583 151),
  (33, .union 1583 167), (22, .union 1583 178), (33, .union 1583 181), (10, .union 1583 271), (10, .union 1583 285),
  (296, .union 1584 448), (292, .union 1585 448), (288, .union 1586 448), (261, .union 1587 448), (290, .union 1588 448),
  (263, .union 1589 448), (260, .union 1590 448), (85, .union 1591 166), (31, .union 1591 179), (5, .union 1591 279),
  (5, .union 1591 299), (22, .union 1591 301), (290, .union 1592 448), (263, .union 1593 448), (260, .union 1594 448),
  (61, .union 1595 178), (25, .union 1595 310), (261, .union 1596 448), (3, .union 1597 143), (34, .union 1597 157),
  (38, .union 1597 313), (31, .union 1597 316), (85, .union 1598 180), (25, .union 1598 283), (5, .union 1598 295),
  (87, .union 1665 448), (85, .union 1666 448), (25, .union 1667 448), (86, .union 1668 448), (29, .union 1669 448),
  (5, .union 1669 1567), (31, .union 1670 1598), (86, .union 1672 448), (34, .union 1673 1597), (31, .union 1674 1597),
  (33, .union 1676 448), (85, .union 1680 448), (33, .union 1681 448), (10, .union 1682 448), (31, .union 1684 1598),
  (31, .union 1688 1583), (85, .union 1696 448), (33, .union 1697 1583), (30, .union 1698 448), (31, .union 1700 1595),
  (31, .union 1704 1598), (5, .union 1712 448), (25, .union 1712 1591), (117, .union 1793 448), (114, .union 1794 448),
  (3, .union 1795 309), (38, .union 1795 448), (7, .union 1795 1667), (20, .union 1795 1682), (115, .union 1796 448),
  (31, .union 1797 448), (39, .union 1797 1597), (67, .union 1798 448), (115, .union 1800 448), (60, .union 1801 448),
  (8, .union 1801 1583), (1, .union 1801 1597), (67, .union 1802 448), (31, .union 1804 448), (38, .union 1804 1591),
  (2, .union 1805 309), (114, .union 1808 448), (69, .union 1809 1595), (66, .union 1810 448), (67, .union 1812 448),
  (67, .union 1816 448), (114, .union 1824 448), (64, .union 1825 448), (5, .union 1825 1554), (41, .union 1826 448),
  (25, .union 1826 1595), (67, .union 1828 448), (67, .union 1832 448), (66, .union 1840 448), (1100, .known 2047),
  (886, .known 2046), (880, .known 2045), (883, .known 2043), (883, .known 2039), (880, .known 2031),
  (880, .known 2015), (1000, .known 1983), (118, .fixed 131 false), (119, .fixed 133 false), (117, .fixed 134 false),
  (119, .fixed 137 false), (117, .fixed 138 false), (118, .fixed 140 false), (118, .fixed 145 false), (116, .fixed 146 false),
  (117, .fixed 148 false), (117, .fixed 152 false), (118, .fixed 161 false), (116, .fixed 162 false), (117, .fixed 164 false),
  (117, .fixed 168 false), (116, .fixed 176 false), (141, .fixed 259 false), (142, .fixed 261 false), (140, .fixed 262 false),
  (142, .fixed 265 false), (140, .fixed 266 false), (141, .fixed 268 false), (141, .fixed 273 false), (139, .fixed 274 false),
  (140, .fixed 276 false), (140, .fixed 280 false), (141, .fixed 289 false), (139, .fixed 290 false), (140, .fixed 292 false),
  (140, .fixed 296 false), (139, .fixed 304 false), (283, .fixed 7 false), (283, .fixed 11 false), (284, .fixed 13 false),
  (282, .fixed 14 false), (282, .fixed 19 false), (283, .fixed 21 false), (281, .fixed 22 false), (283, .fixed 25 false),
  (281, .fixed 26 false), (282, .fixed 28 false), (282, .fixed 35 false), (283, .fixed 37 false), (281, .fixed 38 false),
  (283, .fixed 41 false), (281, .fixed 42 false), (282, .fixed 44 false), (282, .fixed 49 false), (280, .fixed 50 false),
  (281, .fixed 52 false), (281, .fixed 56 false), (283, .fixed 1537 false), (281, .fixed 1538 false), (282, .fixed 1540 false),
  (282, .fixed 1544 false), (281, .fixed 1552 false), (281, .fixed 1568 false), (117, .fixed 1664 false), (140, .fixed 1792 false),
  (27956, .fixed 448 true)]

def sevenTree6Node11 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix11 :=
  .leaf sevenTree6Combo11 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix11
    sevenTree6Combo11 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node11

end UnionClosedBoundary.FiniteMask
