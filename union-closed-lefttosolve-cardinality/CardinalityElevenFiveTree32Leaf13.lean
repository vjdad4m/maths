import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo13 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (7, .score 2), (29, .score 4), (17, .score 6),
  (9, .score 7), (9, .score 8), (13, .score 9), (29, .union 71 23), (125, .union 88 7),
  (95, .union 88 27), (99, .union 88 30), (79, .union 88 71), (7, .union 155 88), (119, .union 157 88),
  (12, .union 158 88), (36, .union 195 153), (99, .union 197 152), (26, .union 263 153), (85, .union 263 154),
  (4, .union 263 197), (59, .union 280 7), (42, .union 282 135), (37, .union 282 263), (7, .union 283 88),
  (26, .union 284 197), (6, .union 284 282), (12, .union 285 88), (88, .union 286 88), (47, .union 323 135),
  (73, .union 326 280), (57, .union 326 284), (1, .union 336 135), (32, .union 387 152), (83, .union 387 195),
  (85, .union 387 281), (130, .union 389 325), (42, .union 390 156), (130, .union 390 198), (99, .union 391 29),
  (5, .union 401 88), (5, .union 402 88), (9, .union 404 88), (128, .union 451 88), (180, .union 453 88),
  (180, .union 454 88), (28, .union 483 71), (15, .union 483 391), (50, .union 486 88), (14, .union 1537 92),
  (69, .union 1537 400), (21, .union 1537 448), (63, .union 1537 450), (12, .union 1537 452), (32, .union 1537 480),
  (24, .union 1538 31), (10, .union 1538 89), (47, .union 1538 156), (19, .union 1538 277), (21, .union 1538 450),
  (135, .union 1538 484), (10, .union 1539 91), (20, .union 1539 94), (10, .union 1540 90), (19, .union 1540 150),
  (23, .union 1540 153), (15, .union 1540 275), (14, .union 1540 448), (61, .union 1540 449), (24, .union 1540 480),
  (31, .union 1540 482), (36, .union 1562 1539), (14, .union 1562 1540), (25, .union 1564 448), (30, .union 1564 1554),
  (124, .union 1600 135), (6, .union 1600 195), (60, .union 1600 1543), (57, .union 1601 7), (62, .union 1601 263),
  (22, .union 1601 482), (20, .union 1601 1554), (12, .union 1602 390), (39, .union 1602 391), (5, .union 1602 480),
  (105, .union 1602 1552), (20, .union 1603 390), (80, .union 1603 1541), (122, .union 1604 1539), (44, .union 1604 1543),
  (105, .union 1605 1543), (60, .union 1606 389), (45, .union 1606 1537), (478, .union 1607 88), (50, .union 1607 485),
  (48, .union 1664 448), (12, .union 1664 480), (188, .union 1664 1542), (170, .union 1665 1541), (65, .union 1665 1560),
  (75, .union 1666 408), (24, .union 1666 481), (26, .union 1666 482), (48, .union 1666 1540), (62, .union 1666 1542),
  (54, .union 1667 449), (32, .union 1667 450), (105, .union 1667 481), (240, .union 1668 88), (367, .union 1669 88),
  (517, .union 1670 88), (72, .union 1671 323), (51, .union 1671 482), (21, .union 1680 88), (19, .union 1680 1539),
  (16, .union 1688 88), (15, .union 1688 389), (151, .union 1728 88), (88, .union 1729 88), (88, .union 1730 88),
  (93, .union 1732 88), (180, .union 1792 88), (6, .union 1792 323), (62, .union 1792 327), (236, .union 1793 88),
  (236, .union 1794 88), (191, .union 1795 88), (240, .union 1796 88), (197, .union 1797 88), (197, .union 1798 88),
  (46, .union 1799 448), (49, .union 1799 480), (27, .union 1799 1561), (4, .union 1808 71), (36, .union 1808 480),
  (38, .union 1816 1539), (7, .union 1856 88), (15, .union 1856 147), (19, .union 1856 149), (62, .union 1856 199),
  (11, .union 1856 208), (19, .union 1856 278), (10, .union 1856 336), (8, .union 1856 1688), (88, .union 1857 88),
  (88, .union 1858 88), (93, .union 1860 88), (226, .union 1920 88), (179, .union 1921 88), (179, .union 1922 88),
  (23, .union 1923 480), (55, .union 1923 1556), (23, .union 1923 1561), (184, .union 1924 88), (3, .union 1925 480),
  (50, .union 1925 1553), (55, .union 1925 1560), (108, .union 1926 452), (124, .union 1984 88), (92, .union 2016 88),
  (1100, .known 2047), (837, .known 2046), (837, .known 2045), (847, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (171, .fixed 67 false), (174, .fixed 69 false), (174, .fixed 70 false), (229, .fixed 131 false),
  (232, .fixed 133 false), (232, .fixed 134 false), (229, .fixed 259 false), (232, .fixed 261 false), (232, .fixed 262 false),
  (163, .fixed 193 false), (163, .fixed 194 false), (167, .fixed 196 false), (163, .fixed 321 false), (163, .fixed 322 false),
  (167, .fixed 324 false), (221, .fixed 385 false), (221, .fixed 386 false), (225, .fixed 388 false), (19, .fixed 81 false),
  (19, .fixed 82 false), (22, .fixed 84 false), (77, .fixed 145 false), (77, .fixed 146 false), (80, .fixed 148 false),
  (77, .fixed 273 false), (77, .fixed 274 false), (80, .fixed 276 false), (85, .fixed 19 false), (88, .fixed 21 false),
  (88, .fixed 22 false), (139, .fixed 25 false), (139, .fixed 26 false), (143, .fixed 28 false), (5918, .fixed 88 true)]

def fiveTree32Node13 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix13 :=
  .leaf fiveTree32Combo13 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix13
    fiveTree32Combo13 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node13

end UnionClosedBoundary.FiniteMask
