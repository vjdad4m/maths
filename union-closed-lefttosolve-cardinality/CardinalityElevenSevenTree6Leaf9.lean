import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo9 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (8, .score 4),
  (8, .score 5), (18, .score 7), (10, .score 8), (16, .score 9), (21, .union 46 27),
  (86, .union 143 29), (74, .union 143 31), (86, .union 143 46), (74, .union 143 47), (181, .union 143 53),
  (55, .union 143 54), (72, .union 143 60), (21, .union 279 39), (74, .union 283 60), (74, .union 285 43),
  (21, .union 286 62), (53, .union 286 143), (52, .union 295 45), (23, .union 295 143), (74, .union 299 143),
  (74, .union 301 143), (11, .union 302 143), (100, .union 307 143), (100, .union 310 143), (34, .union 313 54),
  (66, .union 313 143), (100, .union 314 143), (100, .union 316 143), (32, .union 387 143), (64, .union 389 143),
  (32, .union 390 143), (32, .union 390 387), (64, .union 393 143), (85, .union 401 143), (85, .union 402 143),
  (48, .union 404 58), (36, .union 404 143), (85, .union 408 143), (77, .union 417 143), (85, .union 420 143),
  (34, .union 432 23), (19, .union 432 51), (53, .union 432 143), (8, .union 433 143), (8, .union 440 61),
  (90, .union 449 27), (144, .union 450 143), (42, .union 451 143), (42, .union 454 39), (42, .union 456 143),
  (34, .union 457 57), (67, .union 458 51), (67, .union 460 51), (26, .union 464 58), (149, .union 464 143),
  (92, .union 465 143), (53, .union 466 46), (92, .union 468 143), (62, .union 472 143), (30, .union 472 466),
  (175, .union 480 143), (92, .union 481 143), (36, .union 482 143), (92, .union 484 143), (26, .union 488 279),
  (118, .union 496 143), (155, .union 1539 143), (49, .union 1541 55), (17, .union 1541 58), (101, .union 1541 143),
  (21, .union 1542 27), (74, .union 1542 59), (49, .union 1542 418), (8, .union 1543 271), (57, .union 1545 23),
  (8, .union 1546 186), (45, .union 1546 456), (69, .union 1547 23), (23, .union 1547 57), (96, .union 1548 309),
  (23, .union 1548 453), (62, .union 1549 143), (30, .union 1549 1542), (11, .union 1550 29), (65, .union 1550 58),
  (17, .union 1550 302), (34, .union 1553 60), (79, .union 1553 62), (28, .union 1553 279), (45, .union 1553 424),
  (10, .union 1553 450), (196, .union 1554 143), (8, .union 1555 436), (106, .union 1556 143), (36, .union 1556 418),
  (86, .union 1557 43), (8, .union 1557 188), (24, .union 1557 451), (84, .union 1558 452), (8, .union 1560 179),
  (8, .union 1560 181), (8, .union 1560 185), (64, .union 1560 394), (64, .union 1560 396), (45, .union 1560 488),
  (118, .union 1562 143), (79, .union 1564 143), (135, .union 1569 143), (196, .union 1570 143), (27, .union 1571 27),
  (61, .union 1571 30), (168, .union 1572 143), (24, .union 1572 424), (3, .union 1572 454), (8, .union 1573 182),
  (15, .union 1573 424), (74, .union 1573 1555), (118, .union 1574 1545), (37, .union 1576 29), (40, .union 1576 271),
  (2, .union 1576 309), (68, .union 1576 456), (73, .union 1578 57), (21, .union 1578 488), (24, .union 1578 1556),
  (40, .union 1580 39), (44, .union 1580 453), (34, .union 1580 1558), (217, .union 1584 143), (101, .union 1585 143),
  (8, .union 1585 417), (8, .union 1585 434), (144, .union 1586 143), (65, .union 1588 143), (9, .union 1588 466),
  (30, .union 1590 143), (123, .union 1592 143), (21, .union 1592 1573), (30, .union 1593 1548), (30, .union 1594 143),
  (29, .union 1665 51), (70, .union 1665 452), (69, .union 1666 1588), (30, .union 1666 1596), (63, .union 1668 449),
  (36, .union 1668 1555), (47, .union 1672 302), (33, .union 1672 457), (19, .union 1672 1539), (84, .union 1680 1543),
  (6, .union 1680 1585), (30, .union 1680 1587), (26, .union 1681 59), (8, .union 1682 1541), (18, .union 1682 1576),
  (26, .union 1684 58), (26, .union 1688 1561), (56, .union 1696 482), (64, .union 1696 1561), (26, .union 1697 29),
  (26, .union 1698 1548), (26, .union 1700 57), (26, .union 1704 57), (51, .union 1712 55), (109, .union 1793 45),
  (34, .union 1793 143), (2, .union 1793 309), (30, .union 1793 1546), (57, .union 1794 39), (118, .union 1794 1577),
  (92, .union 1795 143), (175, .union 1796 143), (92, .union 1797 1546), (92, .union 1798 15), (175, .union 1800 143),
  (92, .union 1801 54), (92, .union 1802 61), (62, .union 1804 143), (30, .union 1804 1571), (196, .union 1808 143),
  (118, .union 1809 143), (118, .union 1810 143), (118, .union 1812 143), (118, .union 1816 143), (196, .union 1824 143),
  (118, .union 1825 143), (118, .union 1826 143), (118, .union 1828 143), (118, .union 1832 143), (47, .union 1840 15),
  (28, .union 1840 1561), (38, .union 1840 1564), (30, .union 1840 1589), (30, .union 1841 1576), (30, .union 1842 1556),
  (30, .union 1844 1569), (30, .union 1848 1569), (99, .union 1920 30), (26, .union 1936 143), (26, .union 1952 143),
  (110, .union 1984 143), (21, .union 2000 1585), (21, .union 2016 454), (1100, .known 2047), (790, .known 2046),
  (790, .known 2045), (790, .known 2043), (790, .known 2039), (838, .known 2031), (838, .known 2015),
  (1000, .known 1983), (131, .fixed 131 false), (131, .fixed 133 false), (131, .fixed 134 false), (131, .fixed 137 false),
  (131, .fixed 138 false), (131, .fixed 140 false), (147, .fixed 145 false), (147, .fixed 146 false), (147, .fixed 148 false),
  (147, .fixed 152 false), (147, .fixed 161 false), (147, .fixed 162 false), (147, .fixed 164 false), (147, .fixed 168 false),
  (163, .fixed 176 false), (190, .fixed 259 false), (190, .fixed 261 false), (190, .fixed 262 false), (190, .fixed 265 false),
  (190, .fixed 266 false), (190, .fixed 268 false), (206, .fixed 273 false), (206, .fixed 274 false), (206, .fixed 276 false),
  (206, .fixed 280 false), (206, .fixed 289 false), (206, .fixed 290 false), (206, .fixed 292 false), (206, .fixed 296 false),
  (222, .fixed 304 false), (190, .fixed 7 false), (190, .fixed 11 false), (190, .fixed 13 false), (190, .fixed 14 false),
  (206, .fixed 19 false), (206, .fixed 21 false), (206, .fixed 22 false), (206, .fixed 25 false), (206, .fixed 26 false),
  (206, .fixed 28 false), (206, .fixed 35 false), (206, .fixed 37 false), (206, .fixed 38 false), (206, .fixed 41 false),
  (206, .fixed 42 false), (206, .fixed 44 false), (222, .fixed 49 false), (222, .fixed 50 false), (222, .fixed 52 false),
  (222, .fixed 56 false), (131, .fixed 385 false), (131, .fixed 386 false), (131, .fixed 388 false), (131, .fixed 392 false),
  (147, .fixed 400 false), (147, .fixed 416 false), (217, .fixed 1537 false), (217, .fixed 1538 false), (217, .fixed 1540 false),
  (217, .fixed 1544 false), (234, .fixed 1552 false), (234, .fixed 1568 false), (159, .fixed 1664 false), (217, .fixed 1792 false),
  (201, .fixed 448 false), (64, .fixed 135 false), (64, .fixed 139 false), (64, .fixed 141 false), (64, .fixed 142 false),
  (85, .fixed 147 false), (85, .fixed 149 false), (85, .fixed 150 false), (85, .fixed 153 false), (85, .fixed 154 false),
  (85, .fixed 156 false), (85, .fixed 163 false), (85, .fixed 165 false), (85, .fixed 166 false), (85, .fixed 169 false),
  (85, .fixed 170 false), (85, .fixed 172 false), (106, .fixed 177 false), (106, .fixed 178 false), (106, .fixed 180 false),
  (106, .fixed 184 false), (139, .fixed 263 false), (139, .fixed 267 false), (139, .fixed 269 false), (139, .fixed 270 false),
  (160, .fixed 275 false), (160, .fixed 277 false), (160, .fixed 278 false), (160, .fixed 281 false), (160, .fixed 282 false),
  (160, .fixed 284 false), (160, .fixed 291 false), (160, .fixed 293 false), (160, .fixed 294 false), (160, .fixed 297 false),
  (160, .fixed 298 false), (160, .fixed 300 false), (181, .fixed 305 false), (181, .fixed 306 false), (181, .fixed 308 false),
  (181, .fixed 312 false), (7276, .fixed 143 true)]

def sevenTree6Node9 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix9 :=
  .leaf sevenTree6Combo9 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix9
    sevenTree6Combo9 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node9

end UnionClosedBoundary.FiniteMask
