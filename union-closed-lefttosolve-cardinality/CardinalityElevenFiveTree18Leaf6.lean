import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Combo6 : ShapeLPCombo 11 := [
  (7, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (29, .score 5),
  (11, .score 6), (22, .score 7), (13, .score 9), (14, .union 101 99), (15, .union 102 99),
  (15, .union 102 101), (32, .union 112 43), (31, .union 113 106), (31, .union 113 108), (23, .union 114 45),
  (16, .union 114 46), (9, .union 115 46), (42, .union 116 46), (30, .union 116 105), (15, .union 116 115),
  (24, .union 117 114), (25, .union 118 113), (66, .union 387 39), (8, .union 394 389), (268, .union 416 15),
  (230, .union 416 71), (231, .union 416 75), (231, .union 416 77), (232, .union 416 78), (200, .union 416 79),
  (89, .union 416 120), (104, .union 416 387), (108, .union 416 389), (169, .union 416 390), (142, .union 416 391),
  (184, .union 416 393), (143, .union 416 395), (143, .union 416 397), (143, .union 416 398), (84, .union 416 399),
  (35, .union 448 43), (44, .union 448 45), (146, .union 449 416), (146, .union 450 416), (96, .union 451 416),
  (146, .union 452 416), (96, .union 453 416), (97, .union 454 416), (148, .union 456 416), (98, .union 457 416),
  (98, .union 458 416), (98, .union 460 416), (270, .union 1539 416), (270, .union 1541 416), (270, .union 1542 416),
  (248, .union 1543 416), (268, .union 1545 416), (3, .union 1545 448), (271, .union 1546 416), (249, .union 1547 416),
  (271, .union 1548 416), (249, .union 1549 416), (249, .union 1550 416), (201, .union 1551 416), (110, .union 1568 416),
  (15, .union 1569 394), (53, .union 1569 396), (69, .union 1570 396), (2, .union 1571 416), (69, .union 1572 394),
  (2, .union 1573 416), (2, .union 1574 394), (8, .union 1576 387), (62, .union 1576 389), (3, .union 1577 396),
  (4, .union 1578 396), (4, .union 1580 394), (4, .union 1600 396), (233, .union 1600 416), (233, .union 1601 416),
  (233, .union 1602 416), (202, .union 1603 416), (233, .union 1604 416), (202, .union 1605 416), (203, .union 1606 416),
  (234, .union 1608 416), (204, .union 1609 416), (204, .union 1610 416), (204, .union 1612 416), (32, .union 1632 416),
  (28, .union 1648 416), (83, .union 1920 112), (1, .union 1920 113), (24, .union 1920 114), (26, .union 1920 121),
  (26, .union 1920 122), (26, .union 1920 124), (14, .union 1921 390), (13, .union 1921 394), (13, .union 1921 396),
  (65, .union 1921 422), (40, .union 1921 448), (12, .union 1922 396), (4, .union 1922 421), (81, .union 1922 425),
  (48, .union 1922 448), (78, .union 1923 416), (145, .union 1924 416), (78, .union 1925 416), (79, .union 1926 416),
  (147, .union 1928 416), (80, .union 1929 416), (5, .union 1930 389), (76, .union 1930 416), (5, .union 1932 387),
  (76, .union 1932 416), (10, .union 1952 112), (74, .union 1984 394), (26, .union 1984 396), (64, .union 1985 416),
  (73, .union 1986 416), (25, .union 1988 416), (27, .union 1992 416), (1100, .known 2047), (863, .known 2046),
  (864, .known 2045), (864, .known 2043), (867, .known 2039), (1000, .known 2031), (108, .fixed 35 false),
  (108, .fixed 37 false), (108, .fixed 38 false), (109, .fixed 41 false), (109, .fixed 42 false), (109, .fixed 44 false),
  (235, .fixed 67 false), (235, .fixed 69 false), (236, .fixed 70 false), (236, .fixed 73 false), (236, .fixed 74 false),
  (236, .fixed 76 false), (199, .fixed 385 false), (199, .fixed 386 false), (199, .fixed 388 false), (200, .fixed 392 false),
  (266, .fixed 1537 false), (266, .fixed 1538 false), (266, .fixed 1540 false), (267, .fixed 1544 false), (264, .fixed 7 false),
  (265, .fixed 11 false), (265, .fixed 13 false), (265, .fixed 14 false), (79, .fixed 97 false), (79, .fixed 98 false),
  (79, .fixed 100 false), (80, .fixed 104 false), (10152, .fixed 416 true)]

def fiveTree18Node6 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix6 :=
  .leaf fiveTree18Combo6 (lpPass_from_binaryGeneric fiveTree18Shape (shapeKnown 11 fiveTree18Shape) fiveTree18Fix6
    fiveTree18Combo6 fiveTree18Slots fiveTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree18Node6

end UnionClosedBoundary.FiniteMask
