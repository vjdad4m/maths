import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo14 : ShapeLPCombo 11 := [
  (18, .score 0), (5, .score 1), (5, .score 2), (5, .score 3), (5, .score 4),
  (5, .score 5), (23, .score 7), (19, .score 8), (16, .score 9), (12, .union 142 15),
  (29, .union 142 31), (16, .union 150 15), (12, .union 150 23), (85, .union 150 39), (12, .union 154 27),
  (12, .union 156 29), (85, .union 156 45), (40, .union 158 31), (22, .union 158 51), (31, .union 158 59),
  (12, .union 165 45), (12, .union 166 39), (24, .union 170 27), (85, .union 170 39), (125, .union 182 47),
  (31, .union 184 27), (31, .union 186 27), (66, .union 270 53), (93, .union 270 174), (24, .union 279 30),
  (38, .union 286 154), (24, .union 299 58), (24, .union 302 301), (40, .union 307 30), (24, .union 309 29),
  (1, .union 309 298), (24, .union 310 51), (98, .union 310 142), (6, .union 312 150), (50, .union 312 154),
  (4, .union 314 142), (67, .union 314 166), (82, .union 316 172), (11, .union 316 180), (181, .union 385 15),
  (197, .union 385 23), (112, .union 385 27), (172, .union 385 29), (82, .union 385 30), (123, .union 385 31),
  (195, .union 385 43), (315, .union 385 46), (30, .union 385 47), (104, .union 385 51), (193, .union 385 54),
  (192, .union 385 55), (115, .union 385 57), (225, .union 385 58), (160, .union 385 59), (293, .union 385 60),
  (221, .union 385 62), (155, .union 385 63), (42, .union 385 135), (42, .union 385 139), (42, .union 385 141),
  (42, .union 385 147), (42, .union 385 149), (42, .union 385 153), (33, .union 385 158), (42, .union 385 163),
  (64, .union 385 166), (42, .union 385 169), (80, .union 385 172), (41, .union 385 174), (42, .union 385 177),
  (161, .union 385 178), (150, .union 385 180), (85, .union 385 263), (85, .union 385 267), (85, .union 385 269),
  (44, .union 385 270), (40, .union 385 271), (85, .union 385 275), (85, .union 385 277), (68, .union 385 278),
  (85, .union 385 281), (153, .union 385 282), (93, .union 385 284), (147, .union 385 286), (85, .union 385 291),
  (85, .union 385 293), (201, .union 385 294), (85, .union 385 297), (70, .union 385 298), (185, .union 385 300),
  (85, .union 385 305), (115, .union 385 308), (110, .union 385 312), (40, .union 385 313), (92, .union 385 316),
  (148, .union 385 318), (19, .union 386 54), (11, .union 386 62), (18, .union 386 142), (6, .union 386 150),
  (18, .union 386 170), (30, .union 388 165), (18, .union 388 166), (18, .union 388 284), (37, .union 390 385),
  (55, .union 392 30), (18, .union 392 282), (37, .union 394 385), (37, .union 396 385), (12, .union 400 278),
  (18, .union 400 312), (43, .union 400 314), (37, .union 402 385), (37, .union 404 385), (37, .union 408 385),
  (18, .union 416 300), (18, .union 416 306), (18, .union 416 308), (37, .union 418 385), (37, .union 420 54),
  (37, .union 424 385), (37, .union 432 54), (31, .union 448 150), (76, .union 448 302), (80, .union 450 385),
  (80, .union 452 385), (34, .union 454 385), (55, .union 456 62), (25, .union 456 306), (203, .union 458 385),
  (34, .union 460 385), (80, .union 464 57), (34, .union 466 385), (34, .union 468 385), (34, .union 472 385),
  (80, .union 480 385), (34, .union 482 385), (203, .union 484 385), (34, .union 488 385), (34, .union 496 385),
  (160, .union 1537 385), (248, .union 1538 385), (5, .union 1538 416), (46, .union 1539 302), (103, .union 1539 385),
  (253, .union 1540 385), (92, .union 1541 284), (56, .union 1541 308), (268, .union 1542 385), (35, .union 1543 188),
  (16, .union 1543 279), (68, .union 1543 385), (3, .union 1544 294), (250, .union 1544 385), (50, .union 1545 62),
  (34, .union 1545 170), (40, .union 1545 302), (25, .union 1545 306), (268, .union 1546 385), (118, .union 1547 385),
  (268, .union 1548 385), (118, .union 1549 385), (264, .union 1550 385), (69, .union 1551 385), (25, .union 1552 306),
  (14, .union 1552 308), (208, .union 1552 385), (6, .union 1552 388), (45, .union 1553 154), (64, .union 1553 156),
  (40, .union 1553 285), (268, .union 1554 385), (74, .union 1555 184), (45, .union 1555 385), (268, .union 1556 385),
  (37, .union 1557 47), (36, .union 1557 298), (45, .union 1557 385), (264, .union 1558 385), (69, .union 1559 385),
  (268, .union 1560 385), (118, .union 1561 385), (264, .union 1562 385), (69, .union 1563 385), (264, .union 1564 385),
  (69, .union 1565 385), (241, .union 1566 385), (9, .union 1568 314), (244, .union 1568 385), (8, .union 1569 158),
  (32, .union 1569 282), (3, .union 1569 314), (106, .union 1569 385), (268, .union 1570 385), (118, .union 1571 385),
  (268, .union 1572 385), (118, .union 1573 385), (264, .union 1574 385), (69, .union 1575 385), (255, .union 1576 385),
  (13, .union 1576 416), (118, .union 1577 385), (264, .union 1578 385), (69, .union 1579 385), (264, .union 1580 385),
  (69, .union 1581 385), (241, .union 1582 385), (4, .union 1584 150), (264, .union 1584 385), (118, .union 1585 385),
  (264, .union 1586 385), (69, .union 1587 385), (264, .union 1588 385), (69, .union 1589 385), (241, .union 1590 385),
  (264, .union 1592 385), (69, .union 1593 385), (241, .union 1594 385), (241, .union 1596 385), (98, .union 1598 188),
  (71, .union 1598 278), (16, .union 1598 299), (14, .union 1598 310), (6, .union 1664 309), (117, .union 1664 385),
  (52, .union 1666 30), (49, .union 1666 310), (10, .union 1668 45), (91, .union 1668 298), (16, .union 1670 301),
  (45, .union 1670 385), (101, .union 1672 385), (60, .union 1674 385), (60, .union 1676 385), (101, .union 1680 45),
  (60, .union 1682 385), (60, .union 1684 385), (27, .union 1688 30), (33, .union 1688 54), (79, .union 1696 58),
  (22, .union 1696 306), (60, .union 1698 314), (60, .union 1700 385), (1, .union 1704 29), (59, .union 1704 51),
  (46, .union 1712 30), (14, .union 1712 57), (9, .union 1792 182), (40, .union 1792 283), (88, .union 1792 306),
  (19, .union 1792 312), (16, .union 1793 154), (8, .union 1793 309), (75, .union 1794 61), (29, .union 1794 186),
  (40, .union 1794 295), (45, .union 1796 278), (99, .union 1796 385), (1, .union 1798 30), (6, .union 1798 298),
  (105, .union 1798 385), (26, .union 1800 39), (117, .union 1800 61), (74, .union 1802 186), (38, .union 1802 385),
  (9, .union 1804 60), (57, .union 1804 184), (8, .union 1804 278), (38, .union 1804 385), (61, .union 1806 385),
  (144, .union 1808 385), (112, .union 1810 385), (112, .union 1812 385), (106, .union 1814 385), (13, .union 1816 46),
  (99, .union 1816 385), (61, .union 1818 385), (61, .union 1820 385), (143, .union 1824 53), (1, .union 1824 385),
  (13, .union 1826 190), (99, .union 1826 385), (73, .union 1828 190), (38, .union 1828 385), (61, .union 1830 385),
  (112, .union 1832 385), (61, .union 1834 385), (61, .union 1836 385), (9, .union 1840 54), (103, .union 1840 385),
  (174, .union 1842 385), (75, .union 1844 385), (80, .union 1848 385), (14, .union 1921 43), (27, .union 1921 60),
  (1100, .known 2047), (622, .known 2046), (900, .known 2045), (900, .known 2043), (900, .known 2039),
  (900, .known 2031), (900, .known 2015), (1000, .known 1983), (77, .fixed 131 false), (77, .fixed 133 false),
  (170, .fixed 134 false), (77, .fixed 137 false), (170, .fixed 138 false), (170, .fixed 140 false), (77, .fixed 145 false),
  (170, .fixed 146 false), (170, .fixed 148 false), (170, .fixed 152 false), (77, .fixed 161 false), (170, .fixed 162 false),
  (170, .fixed 164 false), (170, .fixed 168 false), (170, .fixed 176 false), (110, .fixed 259 false), (110, .fixed 261 false),
  (203, .fixed 262 false), (110, .fixed 265 false), (203, .fixed 266 false), (203, .fixed 268 false), (110, .fixed 273 false),
  (203, .fixed 274 false), (203, .fixed 276 false), (203, .fixed 280 false), (110, .fixed 289 false), (203, .fixed 290 false),
  (203, .fixed 292 false), (203, .fixed 296 false), (203, .fixed 304 false), (207, .fixed 7 false), (207, .fixed 11 false),
  (207, .fixed 13 false), (300, .fixed 14 false), (207, .fixed 19 false), (207, .fixed 21 false), (300, .fixed 22 false),
  (207, .fixed 25 false), (300, .fixed 26 false), (300, .fixed 28 false), (207, .fixed 35 false), (207, .fixed 37 false),
  (300, .fixed 38 false), (207, .fixed 41 false), (300, .fixed 42 false), (300, .fixed 44 false), (207, .fixed 49 false),
  (300, .fixed 50 false), (300, .fixed 52 false), (300, .fixed 56 false), (19779, .fixed 385 true)]

def sevenTree6Node14 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix14 :=
  .leaf sevenTree6Combo14 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix14
    sevenTree6Combo14 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node14

end UnionClosedBoundary.FiniteMask
