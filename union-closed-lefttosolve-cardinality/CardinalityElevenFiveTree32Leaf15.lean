import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo15 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (9, .score 2), (26, .score 4), (10, .score 6),
  (10, .score 7), (9, .score 8), (13, .score 9), (90, .union 19 7), (35, .union 25 7),
  (16, .union 71 22), (70, .union 71 23), (40, .union 71 28), (146, .union 88 19), (21, .union 89 19),
  (50, .union 89 30), (52, .union 90 19), (21, .union 90 28), (91, .union 92 19), (146, .union 152 19),
  (71, .union 153 19), (73, .union 154 19), (59, .union 156 22), (32, .union 156 30), (70, .union 158 19),
  (82, .union 195 19), (35, .union 195 29), (135, .union 197 19), (137, .union 198 19), (75, .union 208 19),
  (1, .union 212 19), (82, .union 216 19), (136, .union 263 19), (55, .union 280 7), (14, .union 280 29),
  (84, .union 280 135), (79, .union 281 19), (70, .union 282 19), (11, .union 282 28), (15, .union 283 21),
  (100, .union 284 19), (65, .union 323 19), (60, .union 323 25), (144, .union 325 19), (146, .union 326 19),
  (82, .union 336 19), (9, .union 340 19), (91, .union 344 19), (125, .union 387 19), (144, .union 389 19),
  (115, .union 390 19), (31, .union 390 27), (42, .union 391 19), (9, .union 448 91), (31, .union 451 19),
  (54, .union 453 19), (56, .union 454 19), (84, .union 480 155), (63, .union 481 91), (57, .union 486 19),
  (74, .union 1537 452), (156, .union 1537 482), (13, .union 1538 29), (82, .union 1538 400), (137, .union 1538 450),
  (24, .union 1539 91), (50, .union 1539 155), (99, .union 1539 283), (219, .union 1540 19), (26, .union 1540 448),
  (56, .union 1541 91), (28, .union 1541 483), (102, .union 1543 155), (5, .union 1554 404), (1, .union 1562 1542),
  (45, .union 1562 1553), (1, .union 1562 1556), (69, .union 1564 19), (147, .union 1600 19), (8, .union 1600 25),
  (42, .union 1600 135), (42, .union 1600 1556), (40, .union 1601 408), (66, .union 1601 452), (4, .union 1601 1552),
  (81, .union 1601 1560), (1, .union 1602 25), (51, .union 1602 408), (28, .union 1602 449), (49, .union 1602 1541),
  (64, .union 1602 1552), (86, .union 1603 19), (14, .union 1603 1542), (165, .union 1604 19), (46, .union 1604 481),
  (122, .union 1605 19), (125, .union 1606 19), (54, .union 1607 485), (56, .union 1616 480), (58, .union 1624 19),
  (132, .union 1664 19), (23, .union 1664 26), (59, .union 1664 28), (25, .union 1664 480), (21, .union 1665 28),
  (81, .union 1665 484), (67, .union 1665 1541), (22, .union 1665 1556), (43, .union 1666 481), (52, .union 1666 484),
  (98, .union 1666 1542), (100, .union 1667 19), (160, .union 1668 448), (9, .union 1668 1543), (42, .union 1668 1554),
  (189, .union 1669 19), (223, .union 1670 19), (56, .union 1680 1542), (58, .union 1688 19), (202, .union 1728 19),
  (111, .union 1729 19), (114, .union 1730 19), (136, .union 1732 19), (4, .union 1733 404), (8, .union 1734 155),
  (96, .union 1792 19), (33, .union 1792 25), (73, .union 1792 26), (44, .union 1792 1561), (58, .union 1793 21),
  (42, .union 1793 327), (4, .union 1793 480), (38, .union 1793 484), (57, .union 1793 1552), (45, .union 1794 19),
  (18, .union 1794 29), (32, .union 1794 199), (107, .union 1794 449), (80, .union 1795 19), (31, .union 1795 27),
  (219, .union 1796 19), (66, .union 1797 19), (66, .union 1797 1560), (112, .union 1798 19), (15, .union 1798 452),
  (8, .union 1798 484), (3, .union 1799 480), (65, .union 1808 480), (68, .union 1816 19), (210, .union 1856 19),
  (121, .union 1857 19), (81, .union 1858 19), (43, .union 1858 26), (146, .union 1860 19), (17, .union 1861 19),
  (20, .union 1862 91), (210, .union 1920 19), (78, .union 1921 19), (10, .union 1921 1539), (33, .union 1921 1542),
  (124, .union 1922 19), (146, .union 1924 19), (17, .union 1925 19), (20, .union 1926 19), (135, .union 1984 19),
  (3, .union 1985 19), (143, .union 1986 19), (219, .union 1988 19), (176, .union 2016 19), (1100, .known 2047),
  (762, .known 2046), (767, .known 2045), (810, .known 2043), (1000, .known 2039), (1000, .known 2015),
  (173, .fixed 67 false), (187, .fixed 69 false), (188, .fixed 70 false), (173, .fixed 131 false), (187, .fixed 133 false),
  (188, .fixed 134 false), (179, .fixed 259 false), (193, .fixed 261 false), (195, .fixed 262 false), (180, .fixed 193 false),
  (181, .fixed 194 false), (196, .fixed 196 false), (186, .fixed 321 false), (188, .fixed 322 false), (202, .fixed 324 false),
  (186, .fixed 385 false), (188, .fixed 386 false), (202, .fixed 388 false), (66, .fixed 81 false), (68, .fixed 82 false),
  (82, .fixed 84 false), (66, .fixed 145 false), (68, .fixed 146 false), (82, .fixed 148 false), (73, .fixed 273 false),
  (75, .fixed 274 false), (89, .fixed 276 false), (7547, .fixed 19 true)]

def fiveTree32Node15 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix15 :=
  .leaf fiveTree32Combo15 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix15
    fiveTree32Combo15 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node15

end UnionClosedBoundary.FiniteMask
