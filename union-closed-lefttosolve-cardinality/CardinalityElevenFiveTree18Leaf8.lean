import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Combo8 : ShapeLPCombo 11 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (9, .score 3), (13, .score 5),
  (14, .score 6), (13, .score 7), (9, .score 9), (4, .union 39 11), (53, .union 46 7),
  (48, .union 75 7), (13, .union 77 7), (44, .union 78 7), (112, .union 97 7), (5, .union 99 7),
  (30, .union 100 7), (5, .union 101 7), (5, .union 102 7), (150, .union 104 7), (53, .union 105 7),
  (53, .union 106 7), (53, .union 108 7), (84, .union 112 7), (126, .union 112 13), (107, .union 113 11),
  (20, .union 113 15), (112, .union 114 7), (19, .union 114 11), (25, .union 116 14), (179, .union 120 7),
  (54, .union 121 7), (54, .union 122 7), (54, .union 124 7), (25, .union 394 7), (52, .union 395 7),
  (52, .union 398 7), (191, .union 416 7), (20, .union 416 13), (94, .union 418 14), (1, .union 420 390),
  (182, .union 424 7), (58, .union 425 7), (58, .union 426 7), (58, .union 428 7), (197, .union 448 7),
  (27, .union 449 15), (178, .union 456 7), (53, .union 457 7), (53, .union 458 7), (53, .union 460 7),
  (134, .union 480 7), (153, .union 496 7), (4, .union 1539 111), (93, .union 1539 417), (15, .union 1539 418),
  (56, .union 1539 449), (35, .union 1541 77), (127, .union 1541 420), (6, .union 1541 449), (5, .union 1542 78),
  (63, .union 1542 450), (100, .union 1542 452), (12, .union 1543 448), (29, .union 1543 452), (112, .union 1545 98),
  (53, .union 1545 389), (10, .union 1545 397), (40, .union 1545 417), (82, .union 1546 100), (5, .union 1546 420),
  (25, .union 1547 418), (2, .union 1548 416), (40, .union 1548 449), (66, .union 1548 450), (134, .union 1568 7),
  (74, .union 1568 396), (21, .union 1569 387), (87, .union 1569 396), (44, .union 1569 1546), (31, .union 1570 389),
  (20, .union 1570 1547), (4, .union 1570 1548), (108, .union 1572 394), (64, .union 1572 1549), (184, .union 1576 7),
  (46, .union 1578 390), (60, .union 1578 1550), (106, .union 1580 7), (15, .union 1600 11), (26, .union 1600 14),
  (107, .union 1600 387), (55, .union 1600 1547), (36, .union 1600 1549), (118, .union 1601 7), (43, .union 1601 394),
  (169, .union 1602 393), (42, .union 1603 397), (22, .union 1604 7), (44, .union 1604 389), (40, .union 1604 1550),
  (120, .union 1608 7), (82, .union 1608 390), (16, .union 1608 396), (77, .union 1609 7), (8, .union 1609 393),
  (101, .union 1610 7), (174, .union 1632 7), (48, .union 1633 7), (100, .union 1634 7), (48, .union 1636 7),
  (107, .union 1640 7), (201, .union 1648 7), (48, .union 1649 7), (48, .union 1650 7), (48, .union 1652 7),
  (118, .union 1656 7), (164, .union 1920 7), (51, .union 1920 45), (3, .union 1920 113), (37, .union 1920 1576),
  (42, .union 1920 1605), (2, .union 1921 45), (84, .union 1921 1546), (7, .union 1921 1571), (2, .union 1921 1574),
  (63, .union 1921 1604), (42, .union 1921 1606), (84, .union 1922 1548), (20, .union 1922 1569), (61, .union 1922 1577),
  (34, .union 1922 1612), (45, .union 1923 1577), (53, .union 1924 43), (35, .union 1924 116), (29, .union 1924 1573),
  (16, .union 1924 1609), (67, .union 1924 1612), (21, .union 1925 1548), (25, .union 1925 1574), (38, .union 1926 1570),
  (7, .union 1926 1601), (149, .union 1928 7), (70, .union 1928 116), (18, .union 1928 1573), (21, .union 1928 1574),
  (35, .union 1929 1568), (80, .union 1929 1570), (115, .union 1930 7), (75, .union 1932 7), (40, .union 1932 1571),
  (205, .union 1952 7), (52, .union 1953 7), (52, .union 1954 7), (52, .union 1956 7), (159, .union 1960 7),
  (200, .union 1984 7), (46, .union 1985 7), (46, .union 1986 7), (46, .union 1988 7), (116, .union 1992 7),
  (1100, .known 2047), (708, .known 2046), (708, .known 2045), (708, .known 2043), (821, .known 2039),
  (1000, .known 2031), (112, .fixed 35 false), (112, .fixed 37 false), (112, .fixed 38 false), (149, .fixed 41 false),
  (149, .fixed 42 false), (149, .fixed 44 false), (108, .fixed 67 false), (108, .fixed 69 false), (108, .fixed 70 false),
  (146, .fixed 73 false), (146, .fixed 74 false), (146, .fixed 76 false), (208, .fixed 385 false), (208, .fixed 386 false),
  (208, .fixed 388 false), (246, .fixed 392 false), (239, .fixed 1537 false), (239, .fixed 1538 false), (239, .fixed 1540 false),
  (277, .fixed 1544 false), (5832, .fixed 7 true)]

def fiveTree18Node8 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix8 :=
  .leaf fiveTree18Combo8 (lpPass_from_binaryGeneric fiveTree18Shape (shapeKnown 11 fiveTree18Shape) fiveTree18Fix8
    fiveTree18Combo8 fiveTree18Slots fiveTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree18Node8

end UnionClosedBoundary.FiniteMask
