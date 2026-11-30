import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo17 : ShapeLPCombo 11 := [
  (16, .score 0), (5, .score 1), (5, .score 2), (16, .score 4), (19, .score 6),
  (19, .score 7), (9, .score 8), (11, .score 9), (35, .union 82 71), (98, .union 88 7),
  (7, .union 88 71), (114, .union 193 7), (107, .union 193 19), (112, .union 193 21), (213, .union 193 22),
  (117, .union 193 23), (8, .union 193 25), (251, .union 193 26), (251, .union 193 28), (208, .union 193 30),
  (132, .union 193 31), (43, .union 193 81), (115, .union 193 84), (18, .union 193 86), (48, .union 193 145),
  (120, .union 193 146), (159, .union 193 152), (26, .union 193 154), (26, .union 193 156), (69, .union 193 158),
  (53, .union 194 150), (92, .union 196 90), (23, .union 208 193), (71, .union 263 92), (98, .union 263 193),
  (119, .union 273 193), (191, .union 274 193), (90, .union 275 193), (191, .union 276 193), (90, .union 277 193),
  (182, .union 278 193), (230, .union 280 193), (59, .union 281 135), (232, .union 282 193), (99, .union 283 193),
  (232, .union 284 193), (99, .union 285 193), (212, .union 286 193), (2, .union 321 7), (27, .union 321 88),
  (38, .union 321 193), (27, .union 321 281), (121, .union 322 193), (166, .union 324 193), (49, .union 325 27),
  (62, .union 326 29), (94, .union 336 193), (57, .union 338 193), (44, .union 340 193), (87, .union 344 193),
  (59, .union 346 193), (59, .union 348 193), (24, .union 385 193), (2, .union 386 156), (27, .union 386 193),
  (34, .union 386 326), (136, .union 388 25), (63, .union 389 27), (156, .union 390 193), (47, .union 400 193),
  (29, .union 400 385), (50, .union 402 193), (63, .union 404 193), (10, .union 408 71), (66, .union 410 193),
  (66, .union 412 193), (80, .union 480 193), (26, .union 482 193), (183, .union 484 193), (63, .union 1537 92),
  (120, .union 1537 148), (30, .union 1537 156), (41, .union 1538 86), (45, .union 1538 153), (41, .union 1538 156),
  (15, .union 1538 216), (41, .union 1538 281), (71, .union 1539 386), (35, .union 1539 388), (41, .union 1540 89),
  (32, .union 1540 150), (57, .union 1540 323), (19, .union 1540 344), (22, .union 1540 400), (41, .union 1540 448),
  (31, .union 1540 452), (7, .union 1541 71), (45, .union 1541 322), (45, .union 1541 385), (32, .union 1542 94),
  (32, .union 1542 135), (3, .union 1542 196), (63, .union 1542 387), (102, .union 1542 408), (31, .union 1542 450),
  (19, .union 1542 453), (187, .union 1543 193), (214, .union 1552 193), (119, .union 1553 193), (211, .union 1554 193),
  (74, .union 1555 193), (211, .union 1556 193), (74, .union 1557 193), (187, .union 1558 193), (261, .union 1560 193),
  (134, .union 1561 193), (247, .union 1562 193), (78, .union 1563 193), (247, .union 1564 193), (78, .union 1565 193),
  (212, .union 1566 193), (42, .union 1600 29), (114, .union 1600 154), (32, .union 1600 448), (63, .union 1601 29),
  (14, .union 1601 263), (10, .union 1601 281), (30, .union 1602 25), (11, .union 1602 27), (35, .union 1602 193),
  (34, .union 1603 1540), (101, .union 1604 193), (71, .union 1606 193), (14, .union 1616 193), (6, .union 1616 391),
  (25, .union 1616 1541), (6, .union 1618 94), (14, .union 1618 340), (14, .union 1618 402), (34, .union 1620 193),
  (13, .union 1624 193), (25, .union 1624 1539), (31, .union 1626 158), (31, .union 1628 193), (6, .union 1664 25),
  (112, .union 1664 193), (76, .union 1664 1606), (39, .union 1665 27), (53, .union 1665 326), (177, .union 1666 193),
  (8, .union 1666 325), (41, .union 1667 1616), (26, .union 1668 86), (2, .union 1668 153), (111, .union 1668 193),
  (41, .union 1669 156), (78, .union 1670 193), (92, .union 1680 1538), (134, .union 1682 193), (41, .union 1684 193),
  (11, .union 1688 1538), (1, .union 1688 1540), (86, .union 1688 1541), (3, .union 1688 1670), (51, .union 1690 193),
  (41, .union 1692 193), (20, .union 1728 90), (1, .union 1730 281), (80, .union 1792 82), (6, .union 1792 150),
  (178, .union 1792 193), (75, .union 1793 193), (36, .union 1793 1604), (74, .union 1793 1670), (276, .union 1794 193),
  (4, .union 1795 27), (51, .union 1795 30), (25, .union 1795 71), (31, .union 1795 193), (42, .union 1795 1604),
  (276, .union 1796 193), (105, .union 1797 193), (22, .union 1797 1542), (266, .union 1798 193), (123, .union 1799 193),
  (184, .union 1808 193), (40, .union 1809 193), (153, .union 1810 193), (153, .union 1812 193), (214, .union 1816 193),
  (38, .union 1817 193), (172, .union 1818 193), (172, .union 1820 193), (37, .union 1856 386), (80, .union 1856 1539),
  (34, .union 1856 1605), (74, .union 1858 193), (40, .union 1858 1728), (21, .union 1860 88), (3, .union 1860 1541),
  (46, .union 1860 1668), (8, .union 1860 1797), (53, .union 1862 94), (42, .union 1920 194), (58, .union 1920 198),
  (56, .union 1920 1624), (1, .union 1920 1732), (8, .union 1921 1540), (34, .union 1922 19), (29, .union 1922 21),
  (22, .union 1922 90), (35, .union 1922 1860), (103, .union 1924 1602), (18, .union 1924 1797), (63, .union 1926 193),
  (8, .union 1936 193), (1100, .known 2047), (669, .known 2046), (885, .known 2045), (885, .known 2043),
  (1000, .known 2039), (1000, .known 2015), (115, .fixed 67 false), (115, .fixed 69 false), (187, .fixed 70 false),
  (120, .fixed 131 false), (120, .fixed 133 false), (192, .fixed 134 false), (191, .fixed 259 false), (191, .fixed 261 false),
  (263, .fixed 262 false), (11891, .fixed 193 true)]

def fiveTree32Node17 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix17 :=
  .leaf fiveTree32Combo17 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix17
    fiveTree32Combo17 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node17

end UnionClosedBoundary.FiniteMask
