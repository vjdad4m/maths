import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo9 : ShapeLPCombo 11 := [
  (12, .score 0), (11, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (17, .score 6), (17, .score 7), (9, .score 8), (17, .score 9), (25, .union 143 27),
  (31, .union 155 23), (184, .union 195 15), (62, .union 195 23), (159, .union 195 27), (137, .union 195 29),
  (134, .union 195 30), (4, .union 195 79), (31, .union 195 87), (29, .union 195 91), (43, .union 195 94),
  (38, .union 197 195), (48, .union 198 195), (38, .union 201 195), (48, .union 202 195), (74, .union 204 30),
  (38, .union 209 195), (48, .union 210 195), (94, .union 212 195), (94, .union 216 29), (33, .union 220 30),
  (118, .union 283 195), (175, .union 285 195), (186, .union 286 195), (62, .union 323 195), (118, .union 326 195),
  (109, .union 329 195), (165, .union 332 195), (57, .union 333 195), (3, .union 334 91), (5, .union 334 158),
  (109, .union 337 195), (97, .union 338 195), (165, .union 340 195), (57, .union 341 334), (38, .union 342 195),
  (165, .union 344 195), (9, .union 345 195), (65, .union 346 195), (4, .union 346 334), (125, .union 348 31),
  (102, .union 389 195), (5, .union 390 195), (116, .union 394 195), (134, .union 396 195), (16, .union 401 23),
  (19, .union 401 195), (21, .union 401 204), (7, .union 404 151), (153, .union 404 195), (63, .union 406 23),
  (5, .union 406 158), (25, .union 408 151), (24, .union 412 31), (57, .union 412 94), (13, .union 449 287),
  (61, .union 456 393), (8, .union 468 409), (8, .union 472 159), (30, .union 480 387), (12, .union 482 342),
  (67, .union 484 390), (6, .union 484 408), (73, .union 488 195), (73, .union 496 195), (48, .union 1539 393),
  (136, .union 1541 195), (161, .union 1542 195), (33, .union 1542 287), (182, .union 1545 195), (3, .union 1545 412),
  (18, .union 1546 79), (57, .union 1546 271), (109, .union 1546 325), (7, .union 1546 389), (4, .union 1546 482),
  (92, .union 1547 480), (6, .union 1548 143), (31, .union 1548 396), (57, .union 1548 397), (41, .union 1548 408),
  (69, .union 1548 410), (58, .union 1549 93), (45, .union 1549 157), (46, .union 1549 390), (10, .union 1550 79),
  (118, .union 1550 330), (15, .union 1551 271), (8, .union 1551 460), (152, .union 1553 195), (32, .union 1553 1550),
  (194, .union 1554 195), (13, .union 1555 401), (27, .union 1555 408), (38, .union 1555 1548), (240, .union 1556 195),
  (69, .union 1557 398), (45, .union 1557 408), (33, .union 1558 158), (40, .union 1558 401), (88, .union 1558 402),
  (23, .union 1559 387), (240, .union 1560 195), (141, .union 1561 195), (8, .union 1561 456), (161, .union 1562 195),
  (218, .union 1564 195), (69, .union 1565 464), (88, .union 1601 195), (57, .union 1602 158), (10, .union 1602 387),
  (31, .union 1602 402), (63, .union 1604 195), (2, .union 1605 394), (22, .union 1606 408), (138, .union 1608 195),
  (43, .union 1610 195), (100, .union 1612 195), (118, .union 1616 279), (31, .union 1617 195), (43, .union 1618 157),
  (18, .union 1620 342), (6, .union 1624 220), (46, .union 1624 271), (22, .union 1624 1565), (69, .union 1665 195),
  (10, .union 1665 1563), (98, .union 1666 195), (12, .union 1668 23), (5, .union 1668 404), (92, .union 1668 1543),
  (31, .union 1669 195), (28, .union 1672 195), (3, .union 1672 338), (104, .union 1672 1566), (9, .union 1672 1604),
  (5, .union 1673 1563), (26, .union 1673 1616), (7, .union 1674 287), (4, .union 1674 481), (100, .union 1676 195),
  (13, .union 1680 195), (49, .union 1680 1541), (82, .union 1680 1620), (31, .union 1681 1674), (8, .union 1682 1563),
  (35, .union 1682 1668), (100, .union 1684 195), (8, .union 1688 195), (42, .union 1688 1539), (6, .union 1688 1608),
  (48, .union 1728 345), (49, .union 1793 409), (69, .union 1793 452), (14, .union 1793 1555), (27, .union 1793 1624),
  (31, .union 1794 93), (22, .union 1794 450), (72, .union 1794 1604), (43, .union 1794 1670), (61, .union 1795 195),
  (215, .union 1796 195), (118, .union 1797 195), (129, .union 1798 195), (215, .union 1800 195), (118, .union 1801 195),
  (129, .union 1802 195), (186, .union 1804 195), (53, .union 1805 195), (18, .union 1806 338), (29, .union 1806 1605),
  (215, .union 1808 195), (118, .union 1809 195), (129, .union 1810 195), (186, .union 1812 195), (9, .union 1813 1665),
  (44, .union 1813 1688), (67, .union 1814 195), (186, .union 1816 195), (22, .union 1817 1606), (31, .union 1817 1609),
  (48, .union 1818 1539), (19, .union 1818 1806), (57, .union 1820 405), (42, .union 1820 412), (35, .union 1820 1557),
  (118, .union 1856 195), (12, .union 1858 195), (69, .union 1860 195), (69, .union 1864 195), (69, .union 1872 195),
  (118, .union 1920 195), (12, .union 1922 195), (69, .union 1924 195), (69, .union 1928 195), (25, .union 1932 195),
  (69, .union 1936 195), (1100, .known 2047), (745, .known 2046), (767, .known 2045), (876, .known 2043),
  (876, .known 2039), (876, .known 2031), (1000, .known 2015), (121, .fixed 67 false), (157, .fixed 69 false),
  (165, .fixed 70 false), (157, .fixed 73 false), (165, .fixed 74 false), (201, .fixed 76 false), (157, .fixed 81 false),
  (165, .fixed 82 false), (201, .fixed 84 false), (201, .fixed 88 false), (121, .fixed 131 false), (157, .fixed 133 false),
  (165, .fixed 134 false), (157, .fixed 137 false), (165, .fixed 138 false), (201, .fixed 140 false), (157, .fixed 145 false),
  (165, .fixed 146 false), (201, .fixed 148 false), (201, .fixed 152 false), (176, .fixed 259 false), (212, .fixed 261 false),
  (220, .fixed 262 false), (212, .fixed 265 false), (220, .fixed 266 false), (256, .fixed 268 false), (212, .fixed 273 false),
  (220, .fixed 274 false), (256, .fixed 276 false), (256, .fixed 280 false), (82, .fixed 193 false), (90, .fixed 194 false),
  (126, .fixed 196 false), (126, .fixed 200 false), (126, .fixed 208 false), (137, .fixed 321 false), (145, .fixed 322 false),
  (181, .fixed 324 false), (181, .fixed 328 false), (181, .fixed 336 false), (137, .fixed 385 false), (145, .fixed 386 false),
  (181, .fixed 388 false), (181, .fixed 392 false), (181, .fixed 400 false), (196, .fixed 7 false), (196, .fixed 11 false),
  (232, .fixed 13 false), (240, .fixed 14 false), (196, .fixed 19 false), (232, .fixed 21 false), (240, .fixed 22 false),
  (232, .fixed 25 false), (240, .fixed 26 false), (276, .fixed 28 false), (196, .fixed 1537 false), (203, .fixed 1538 false),
  (240, .fixed 1540 false), (240, .fixed 1544 false), (240, .fixed 1552 false), (165, .fixed 1600 false), (165, .fixed 1664 false),
  (220, .fixed 1792 false), (106, .fixed 448 false), (88, .fixed 71 false), (88, .fixed 75 false), (135, .fixed 77 false),
  (144, .fixed 78 false), (88, .fixed 83 false), (135, .fixed 85 false), (144, .fixed 86 false), (135, .fixed 89 false),
  (144, .fixed 90 false), (191, .fixed 92 false), (88, .fixed 135 false), (88, .fixed 139 false), (135, .fixed 141 false),
  (144, .fixed 142 false), (88, .fixed 147 false), (135, .fixed 149 false), (144, .fixed 150 false), (135, .fixed 153 false),
  (144, .fixed 154 false), (191, .fixed 156 false), (159, .fixed 263 false), (159, .fixed 267 false), (205, .fixed 269 false),
  (215, .fixed 270 false), (159, .fixed 275 false), (205, .fixed 277 false), (215, .fixed 278 false), (205, .fixed 281 false),
  (215, .fixed 282 false), (261, .fixed 284 false), (9014, .fixed 195 true)]

def sixTree12Node9 : ShapeUnsat 11 sixTree12Shape sixTree12Fix9 :=
  .leaf sixTree12Combo9 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix9
    sixTree12Combo9 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node9

end UnionClosedBoundary.FiniteMask
