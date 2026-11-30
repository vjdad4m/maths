import CardinalityElevenFiveTree26Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree26Combo2 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (10, .score 2), (26, .score 4), (19, .score 6),
  (15, .score 7), (10, .score 9), (95, .union 67 19), (52, .union 71 19), (11, .union 81 7),
  (11, .union 82 7), (3, .union 84 7), (15, .union 84 19), (85, .union 88 19), (9, .union 92 19),
  (68, .union 97 19), (77, .union 97 21), (77, .union 98 22), (116, .union 98 25), (59, .union 99 19),
  (23, .union 99 25), (21, .union 99 26), (16, .union 99 29), (200, .union 100 19), (84, .union 101 19),
  (22, .union 102 27), (102, .union 450 19), (111, .union 452 19), (8, .union 453 19), (8, .union 454 19),
  (197, .union 480 19), (10, .union 481 7), (103, .union 481 19), (113, .union 482 19), (124, .union 484 19),
  (123, .union 1537 26), (71, .union 1537 70), (65, .union 1537 400), (25, .union 1538 28), (51, .union 1538 400),
  (76, .union 1538 408), (36, .union 1538 409), (36, .union 1538 410), (35, .union 1538 412), (95, .union 1539 120),
  (128, .union 1539 448), (18, .union 1540 19), (25, .union 1540 29), (28, .union 1540 101), (111, .union 1540 102),
  (85, .union 1540 112), (37, .union 1541 27), (48, .union 1541 97), (36, .union 1541 101), (39, .union 1541 401),
  (48, .union 1541 404), (25, .union 1541 449), (15, .union 1542 102), (9, .union 1542 116), (39, .union 1542 402),
  (58, .union 1542 408), (36, .union 1542 448), (76, .union 1542 449), (145, .union 1543 19), (12, .union 1543 412),
  (27, .union 1552 385), (78, .union 1552 388), (47, .union 1552 390), (85, .union 1553 388), (40, .union 1554 386),
  (44, .union 1554 390), (90, .union 1556 386), (4, .union 1556 389), (30, .union 1560 7), (108, .union 1560 385),
  (38, .union 1560 387), (4, .union 1560 391), (92, .union 1561 386), (24, .union 1562 7), (1, .union 1562 386),
  (67, .union 1562 388), (86, .union 1563 385), (103, .union 1564 19), (200, .union 1600 19), (84, .union 1601 19),
  (15, .union 1601 387), (35, .union 1601 390), (13, .union 1601 391), (88, .union 1602 389), (60, .union 1602 390),
  (53, .union 1603 389), (157, .union 1604 19), (64, .union 1605 19), (64, .union 1606 19), (36, .union 1632 7),
  (124, .union 1632 387), (83, .union 1632 391), (166, .union 1633 19), (3, .union 1633 385), (169, .union 1634 19),
  (53, .union 1635 7), (180, .union 1636 19), (178, .union 1637 19), (192, .union 1638 19), (60, .union 1920 19),
  (44, .union 1920 29), (28, .union 1920 30), (24, .union 1920 67), (126, .union 1920 69), (212, .union 1921 19),
  (5, .union 1921 25), (52, .union 1922 28), (56, .union 1922 30), (55, .union 1922 70), (53, .union 1922 103),
  (16, .union 1923 27), (74, .union 1923 28), (19, .union 1923 99), (228, .union 1924 19), (122, .union 1925 19),
  (122, .union 1926 19), (5, .union 1936 7), (42, .union 1936 389), (47, .union 1944 19), (124, .union 1984 19),
  (138, .union 2016 19), (1100, .known 2047), (778, .known 2046), (778, .known 2045), (799, .known 2043),
  (1000, .known 2039), (1000, .known 2015), (4136, .fixed 19 true)]

def fiveTree26Node2 : ShapeUnsat 11 fiveTree26Shape fiveTree26Fix2 :=
  .leaf fiveTree26Combo2 (lpPass_from_binaryGeneric fiveTree26Shape (shapeKnown 11 fiveTree26Shape) fiveTree26Fix2
    fiveTree26Combo2 fiveTree26Slots fiveTree26Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree26Node2

end UnionClosedBoundary.FiniteMask
