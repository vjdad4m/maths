import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo11 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (5, .score 4),
  (20, .score 6), (20, .score 7), (12, .score 8), (15, .score 9), (58, .union 139 78),
  (129, .union 141 75), (27, .union 142 78), (49, .union 142 92), (54, .union 147 90), (49, .union 150 86),
  (22, .union 150 92), (56, .union 153 87), (27, .union 153 91), (32, .union 153 92), (32, .union 153 93),
  (67, .union 154 79), (62, .union 154 91), (57, .union 156 93), (89, .union 156 94), (15, .union 195 31),
  (15, .union 197 87), (15, .union 201 31), (15, .union 202 31), (15, .union 204 31), (34, .union 209 31),
  (34, .union 210 31), (16, .union 212 31), (18, .union 212 87), (34, .union 216 31), (92, .union 275 15),
  (46, .union 323 277), (45, .union 325 277), (46, .union 326 27), (31, .union 326 29), (8, .union 326 135),
  (13, .union 327 83), (37, .union 329 147), (39, .union 329 323), (2, .union 330 77), (26, .union 330 92),
  (52, .union 330 142), (85, .union 332 263), (48, .union 337 27), (34, .union 338 30), (35, .union 339 155),
  (1, .union 340 23), (101, .union 340 27), (7, .union 342 31), (20, .union 342 158), (60, .union 344 85),
  (42, .union 344 135), (28, .union 345 151), (28, .union 346 155), (13, .union 395 29), (228, .union 448 23),
  (133, .union 448 83), (15, .union 448 198), (198, .union 448 267), (198, .union 448 269), (198, .union 448 270),
  (152, .union 448 271), (91, .union 448 275), (216, .union 448 278), (145, .union 448 279), (216, .union 448 281),
  (216, .union 448 282), (174, .union 448 283), (216, .union 448 284), (174, .union 448 285), (174, .union 448 286),
  (195, .union 448 287), (52, .union 448 331), (13, .union 448 333), (80, .union 448 341), (8, .union 448 342),
  (8, .union 448 345), (8, .union 448 346), (85, .union 448 387), (85, .union 448 389), (109, .union 448 390),
  (85, .union 448 393), (85, .union 448 394), (85, .union 448 396), (103, .union 448 401), (103, .union 448 402),
  (103, .union 448 404), (103, .union 448 408), (34, .union 480 275), (240, .union 1539 448), (240, .union 1541 448),
  (240, .union 1542 448), (203, .union 1543 448), (13, .union 1545 397), (226, .union 1545 448), (240, .union 1546 448),
  (203, .union 1547 448), (35, .union 1548 410), (10, .union 1548 412), (194, .union 1548 448), (203, .union 1549 448),
  (203, .union 1550 448), (137, .union 1551 448), (13, .union 1553 391), (244, .union 1553 448), (115, .union 1554 89),
  (3, .union 1554 135), (14, .union 1554 325), (55, .union 1554 337), (35, .union 1554 403), (35, .union 1554 405),
  (225, .union 1555 448), (258, .union 1556 448), (225, .union 1557 448), (225, .union 1558 448), (163, .union 1559 448),
  (258, .union 1560 448), (225, .union 1561 448), (225, .union 1562 448), (163, .union 1563 448), (225, .union 1564 448),
  (163, .union 1565 448), (163, .union 1566 448), (7, .union 1601 71), (70, .union 1601 139), (49, .union 1601 150),
  (100, .union 1602 77), (26, .union 1602 150), (14, .union 1603 29), (51, .union 1603 86), (100, .union 1604 29),
  (26, .union 1604 77), (65, .union 1605 27), (65, .union 1606 85), (22, .union 1608 15), (15, .union 1608 29),
  (74, .union 1608 30), (2, .union 1608 135), (65, .union 1609 30), (65, .union 1610 149), (24, .union 1612 15),
  (41, .union 1612 90), (55, .union 1616 147), (71, .union 1616 149), (18, .union 1616 154), (87, .union 1617 30),
  (73, .union 1618 135), (4, .union 1618 149), (30, .union 1624 23), (28, .union 1624 279), (126, .union 1665 448),
  (69, .union 1666 338), (58, .union 1666 448), (19, .union 1667 448), (28, .union 1667 1624), (126, .union 1668 448),
  (65, .union 1669 448), (65, .union 1670 448), (51, .union 1672 90), (57, .union 1672 448), (18, .union 1672 1667),
  (65, .union 1673 448), (37, .union 1674 263), (19, .union 1674 448), (9, .union 1674 1618), (65, .union 1676 448),
  (161, .union 1680 448), (87, .union 1681 448), (87, .union 1682 448), (87, .union 1684 29), (87, .union 1688 448),
  (9, .union 1793 329), (35, .union 1793 409), (25, .union 1793 412), (126, .union 1793 448), (196, .union 1794 448),
  (149, .union 1795 448), (17, .union 1796 92), (26, .union 1796 325), (13, .union 1796 334), (13, .union 1796 398),
  (126, .union 1796 448), (46, .union 1797 263), (103, .union 1797 448), (43, .union 1798 78), (3, .union 1798 95),
  (103, .union 1798 448), (120, .union 1799 448), (196, .union 1800 448), (30, .union 1801 263), (116, .union 1801 448),
  (2, .union 1801 480), (149, .union 1802 448), (74, .union 1803 448), (149, .union 1804 448), (74, .union 1805 448),
  (74, .union 1806 448), (121, .union 1808 71), (22, .union 1808 85), (31, .union 1808 89), (4, .union 1808 330),
  (35, .union 1808 406), (125, .union 1809 277), (46, .union 1809 448), (171, .union 1810 448), (100, .union 1811 448),
  (105, .union 1812 15), (47, .union 1812 86), (6, .union 1812 149), (13, .union 1812 1728), (225, .union 1813 448),
  (100, .union 1814 448), (4, .union 1816 31), (56, .union 1816 143), (78, .union 1816 157), (33, .union 1816 448),
  (100, .union 1817 448), (13, .union 1818 1608), (87, .union 1818 1620), (100, .union 1820 448), (27, .union 1856 31),
  (29, .union 1856 151), (26, .union 1856 155), (11, .union 1857 151), (11, .union 1858 348), (11, .union 1860 143),
  (11, .union 1864 31), (33, .union 1872 448), (69, .union 1920 158), (14, .union 1920 348), (11, .union 1921 157),
  (11, .union 1922 151), (11, .union 1924 348), (11, .union 1928 151), (33, .union 1936 448), (1, .union 1986 398),
  (1100, .known 2047), (849, .known 2046), (849, .known 2045), (849, .known 2043), (849, .known 2039),
  (892, .known 2031), (1000, .known 2015), (161, .fixed 67 false), (161, .fixed 69 false), (161, .fixed 70 false),
  (161, .fixed 73 false), (161, .fixed 74 false), (161, .fixed 76 false), (175, .fixed 81 false), (175, .fixed 82 false),
  (175, .fixed 84 false), (175, .fixed 88 false), (161, .fixed 131 false), (161, .fixed 133 false), (161, .fixed 134 false),
  (161, .fixed 137 false), (161, .fixed 138 false), (161, .fixed 140 false), (175, .fixed 145 false), (175, .fixed 146 false),
  (175, .fixed 148 false), (175, .fixed 152 false), (215, .fixed 259 false), (215, .fixed 261 false), (215, .fixed 262 false),
  (215, .fixed 265 false), (215, .fixed 266 false), (215, .fixed 268 false), (229, .fixed 273 false), (229, .fixed 274 false),
  (229, .fixed 276 false), (229, .fixed 280 false), (73, .fixed 193 false), (73, .fixed 194 false), (73, .fixed 196 false),
  (73, .fixed 200 false), (87, .fixed 208 false), (127, .fixed 321 false), (127, .fixed 322 false), (127, .fixed 324 false),
  (127, .fixed 328 false), (141, .fixed 336 false), (127, .fixed 385 false), (127, .fixed 386 false), (127, .fixed 388 false),
  (127, .fixed 392 false), (141, .fixed 400 false), (249, .fixed 7 false), (249, .fixed 11 false), (249, .fixed 13 false),
  (249, .fixed 14 false), (263, .fixed 19 false), (263, .fixed 21 false), (263, .fixed 22 false), (263, .fixed 25 false),
  (263, .fixed 26 false), (263, .fixed 28 false), (248, .fixed 1537 false), (248, .fixed 1538 false), (248, .fixed 1540 false),
  (248, .fixed 1544 false), (262, .fixed 1552 false), (160, .fixed 1600 false), (160, .fixed 1664 false), (214, .fixed 1792 false),
  (12880, .fixed 448 true)]

def sixTree12Node11 : ShapeUnsat 11 sixTree12Shape sixTree12Fix11 :=
  .leaf sixTree12Combo11 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix11
    sixTree12Combo11 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node11

end UnionClosedBoundary.FiniteMask
