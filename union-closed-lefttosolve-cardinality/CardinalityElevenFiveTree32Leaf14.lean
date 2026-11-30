import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo14 : ShapeLPCombo 11 := [
  (11, .score 0), (7, .score 1), (7, .score 2), (30, .score 4), (13, .score 6),
  (11, .score 7), (9, .score 8), (11, .score 9), (167, .union 25 7), (148, .union 71 25),
  (54, .union 88 7), (40, .union 88 27), (3, .union 89 26), (42, .union 90 25), (42, .union 92 26),
  (15, .union 152 27), (100, .union 152 30), (24, .union 153 26), (6, .union 153 27), (69, .union 154 25),
  (69, .union 156 26), (164, .union 158 25), (118, .union 195 25), (118, .union 197 25), (398, .union 198 25),
  (20, .union 208 25), (12, .union 216 25), (141, .union 263 25), (50, .union 263 135), (60, .union 280 29),
  (66, .union 280 135), (30, .union 281 28), (16, .union 281 135), (85, .union 282 25), (85, .union 284 25),
  (133, .union 323 25), (133, .union 325 25), (172, .union 326 25), (32, .union 336 25), (27, .union 344 25),
  (160, .union 387 25), (160, .union 389 25), (91, .union 390 25), (108, .union 390 28), (156, .union 391 25),
  (4, .union 449 155), (36, .union 451 25), (36, .union 453 25), (84, .union 454 25), (90, .union 480 285),
  (90, .union 486 25), (44, .union 1537 31), (51, .union 1537 400), (22, .union 1537 448), (124, .union 1537 484),
  (108, .union 1538 31), (5, .union 1538 150), (86, .union 1538 450), (72, .union 1538 481), (149, .union 1540 448),
  (32, .union 1540 449), (90, .union 1540 482), (34, .union 1541 483), (5, .union 1542 94), (14, .union 1542 286),
  (30, .union 1562 1539), (18, .union 1562 1541), (16, .union 1562 1561), (64, .union 1564 25), (165, .union 1600 25),
  (61, .union 1600 1543), (7, .union 1601 482), (34, .union 1601 1542), (132, .union 1601 1543), (213, .union 1602 25),
  (92, .union 1603 25), (32, .union 1603 1541), (213, .union 1604 25), (92, .union 1605 25), (23, .union 1605 1539),
  (9, .union 1605 1542), (171, .union 1606 25), (301, .union 1607 25), (34, .union 1607 485), (4, .union 1616 1539),
  (127, .union 1664 25), (120, .union 1664 1542), (55, .union 1665 450), (40, .union 1665 452), (105, .union 1665 1541),
  (216, .union 1666 25), (16, .union 1666 1542), (7, .union 1666 1560), (44, .union 1667 25), (76, .union 1667 480),
  (10, .union 1667 481), (26, .union 1667 1556), (67, .union 1668 449), (50, .union 1668 452), (52, .union 1668 1552),
  (70, .union 1668 1560), (260, .union 1669 25), (340, .union 1670 25), (83, .union 1671 25), (31, .union 1680 1539),
  (26, .union 1688 1542), (182, .union 1728 25), (86, .union 1729 25), (134, .union 1730 25), (134, .union 1732 25),
  (57, .union 1734 155), (44, .union 1792 135), (21, .union 1792 278), (74, .union 1792 327), (2, .union 1792 400),
  (54, .union 1792 408), (33, .union 1792 1554), (33, .union 1792 1556), (104, .union 1793 25), (55, .union 1793 199),
  (33, .union 1793 481), (22, .union 1793 1553), (2, .union 1793 1556), (164, .union 1794 25), (43, .union 1794 1541),
  (48, .union 1794 1560), (70, .union 1795 25), (51, .union 1795 452), (38, .union 1795 484), (16, .union 1795 1552),
  (234, .union 1796 25), (21, .union 1796 1539), (40, .union 1797 480), (65, .union 1797 482), (41, .union 1797 1552),
  (29, .union 1797 1554), (223, .union 1798 25), (170, .union 1799 25), (46, .union 1808 1539), (45, .union 1816 1542),
  (198, .union 1856 25), (105, .union 1857 25), (153, .union 1858 25), (23, .union 1859 285), (153, .union 1860 25),
  (23, .union 1861 25), (51, .union 1862 283), (28, .union 1862 285), (224, .union 1920 25), (61, .union 1921 25),
  (76, .union 1921 1539), (185, .union 1922 25), (137, .union 1923 25), (185, .union 1924 25), (61, .union 1925 25),
  (118, .union 1926 25), (115, .union 1984 25), (121, .union 1986 25), (235, .union 1988 25), (127, .union 2016 25),
  (1100, .known 2047), (760, .known 2046), (851, .known 2045), (851, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (176, .fixed 67 false), (176, .fixed 69 false), (207, .fixed 70 false), (197, .fixed 131 false),
  (197, .fixed 133 false), (227, .fixed 134 false), (209, .fixed 259 false), (209, .fixed 261 false), (239, .fixed 262 false),
  (152, .fixed 193 false), (183, .fixed 194 false), (183, .fixed 196 false), (164, .fixed 321 false), (195, .fixed 322 false),
  (195, .fixed 324 false), (185, .fixed 385 false), (216, .fixed 386 false), (216, .fixed 388 false), (14, .fixed 81 false),
  (44, .fixed 82 false), (44, .fixed 84 false), (34, .fixed 145 false), (65, .fixed 146 false), (65, .fixed 148 false),
  (46, .fixed 273 false), (77, .fixed 274 false), (77, .fixed 276 false), (58, .fixed 19 false), (58, .fixed 21 false),
  (89, .fixed 22 false), (8853, .fixed 25 true)]

def fiveTree32Node14 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix14 :=
  .leaf fiveTree32Combo14 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix14
    fiveTree32Combo14 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node14

end UnionClosedBoundary.FiniteMask
