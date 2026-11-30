import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Combo10 : ShapeLPCombo 11 := [
  (17, .score 0), (17, .score 1), (3, .score 2), (3, .score 3), (26, .score 5),
  (10, .score 6), (12, .score 7), (11, .score 9), (9, .union 35 13), (130, .union 35 15),
  (86, .union 67 35), (75, .union 69 35), (132, .union 70 35), (158, .union 74 35), (235, .union 76 35),
  (15, .union 97 35), (30, .union 98 35), (50, .union 100 13), (50, .union 104 35), (4, .union 108 13),
  (39, .union 108 14), (62, .union 108 35), (15, .union 108 38), (28, .union 112 7), (123, .union 112 35),
  (24, .union 113 35), (24, .union 114 35), (150, .union 116 35), (150, .union 120 35), (136, .union 124 35),
  (92, .union 385 35), (45, .union 385 76), (29, .union 386 35), (108, .union 386 44), (57, .union 386 73),
  (80, .union 387 35), (289, .union 388 35), (289, .union 392 35), (2, .union 392 37), (16, .union 395 73),
  (34, .union 395 78), (139, .union 396 35), (18, .union 396 69), (43, .union 396 77), (204, .union 397 35),
  (48, .union 398 35), (107, .union 398 77), (31, .union 416 78), (47, .union 416 389), (47, .union 416 390),
  (41, .union 420 13), (73, .union 424 73), (64, .union 428 13), (7, .union 428 76), (248, .union 448 35),
  (122, .union 449 35), (73, .union 450 7), (275, .union 452 35), (73, .union 453 35), (120, .union 454 35),
  (275, .union 456 35), (82, .union 457 35), (127, .union 458 35), (289, .union 460 35), (214, .union 461 35),
  (108, .union 462 35), (65, .union 480 13), (5, .union 480 14), (22, .union 484 14), (16, .union 484 35),
  (38, .union 488 14), (74, .union 496 35), (163, .union 1537 35), (32, .union 1537 74), (7, .union 1537 424),
  (26, .union 1538 35), (6, .union 1538 67), (84, .union 1538 420), (51, .union 1539 385), (39, .union 1539 394),
  (275, .union 1540 35), (15, .union 1540 97), (9, .union 1540 458), (11, .union 1541 78), (127, .union 1541 394),
  (77, .union 1541 450), (24, .union 1542 69), (110, .union 1542 389), (46, .union 1542 424), (21, .union 1542 449),
  (56, .union 1543 75), (6, .union 1543 385), (48, .union 1544 70), (2, .union 1544 388), (78, .union 1544 390),
  (50, .union 1544 391), (8, .union 1544 399), (35, .union 1544 428), (63, .union 1544 453), (15, .union 1544 454),
  (138, .union 1545 35), (77, .union 1545 100), (137, .union 1546 35), (78, .union 1546 104), (19, .union 1547 75),
  (44, .union 1547 79), (147, .union 1548 35), (44, .union 1548 38), (44, .union 1548 41), (50, .union 1548 45),
  (50, .union 1548 46), (6, .union 1548 416), (216, .union 1549 35), (12, .union 1550 35), (9, .union 1550 393),
  (10, .union 1550 394), (131, .union 1550 396), (53, .union 1550 457), (14, .union 1551 73), (7, .union 1551 449),
  (2, .union 1568 73), (50, .union 1568 77), (87, .union 1568 393), (10, .union 1569 393), (10, .union 1570 70),
  (72, .union 1572 69), (63, .union 1572 78), (100, .union 1576 393), (36, .union 1576 1538), (28, .union 1580 73),
  (60, .union 1580 78), (30, .union 1580 394), (29, .union 1600 7), (197, .union 1600 35), (31, .union 1600 37),
  (159, .union 1601 35), (6, .union 1602 7), (66, .union 1602 42), (48, .union 1602 389), (38, .union 1602 398),
  (285, .union 1604 35), (57, .union 1605 35), (80, .union 1605 390), (10, .union 1605 398), (125, .union 1606 35),
  (15, .union 1606 38), (7, .union 1606 42), (285, .union 1608 35), (44, .union 1609 35), (40, .union 1609 37),
  (63, .union 1609 44), (9, .union 1610 11), (139, .union 1610 35), (301, .union 1612 35), (122, .union 1613 35),
  (170, .union 1614 35), (79, .union 1632 14), (50, .union 1636 1538), (50, .union 1640 14), (86, .union 1648 35),
  (50, .union 1652 35), (50, .union 1656 11), (290, .union 1920 35), (50, .union 1921 11), (30, .union 1921 41),
  (74, .union 1921 71), (28, .union 1922 11), (126, .union 1922 35), (307, .union 1924 35), (130, .union 1925 35),
  (130, .union 1926 35), (307, .union 1928 35), (130, .union 1929 35), (130, .union 1930 35), (314, .union 1932 35),
  (93, .union 1933 35), (313, .union 1934 35), (42, .union 1952 35), (15, .union 1952 1542), (15, .union 1956 35),
  (15, .union 1960 35), (239, .union 1984 35), (50, .union 1985 35), (50, .union 1986 35), (231, .union 1988 35),
  (231, .union 1992 35), (1100, .known 2047), (638, .known 2046), (638, .known 2045), (931, .known 2043),
  (931, .known 2039), (1000, .known 2031), (11082, .fixed 35 true)]

def fiveTree18Node10 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix10 :=
  .leaf fiveTree18Combo10 (lpPass_from_binaryGeneric fiveTree18Shape (shapeKnown 11 fiveTree18Shape) fiveTree18Fix10
    fiveTree18Combo10 fiveTree18Slots fiveTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree18Node10

end UnionClosedBoundary.FiniteMask
