import CardinalityElevenFiveTree26Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree26Combo1 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (23, .score 4), (23, .score 6),
  (15, .score 7), (15, .score 9), (53, .union 71 26), (18, .union 82 29), (71, .union 88 7),
  (9, .union 89 7), (9, .union 92 7), (107, .union 98 25), (69, .union 98 28), (58, .union 99 30),
  (85, .union 100 23), (16, .union 100 25), (39, .union 100 26), (43, .union 100 27), (90, .union 101 30),
  (1, .union 450 389), (83, .union 452 387), (8, .union 453 386), (7, .union 454 7), (1, .union 454 99),
  (83, .union 480 391), (9, .union 481 114), (8, .union 481 405), (37, .union 484 387), (18, .union 1537 81),
  (18, .union 1537 84), (71, .union 1537 112), (98, .union 1537 400), (36, .union 1537 448), (31, .union 1538 400),
  (59, .union 1538 401), (22, .union 1538 448), (8, .union 1538 451), (68, .union 1538 480), (54, .union 1538 484),
  (83, .union 1539 402), (54, .union 1539 450), (91, .union 1539 482), (25, .union 1540 401), (65, .union 1540 408),
  (81, .union 1540 409), (71, .union 1540 448), (9, .union 1541 90), (4, .union 1541 99), (77, .union 1541 120),
  (65, .union 1541 404), (8, .union 1541 406), (65, .union 1541 408), (78, .union 1542 31), (11, .union 1542 71),
  (74, .union 1542 412), (65, .union 1542 481), (41, .union 1543 25), (115, .union 1543 102), (8, .union 1543 403),
  (21, .union 1543 408), (96, .union 1552 7), (20, .union 1552 387), (14, .union 1552 388), (20, .union 1553 71),
  (49, .union 1553 386), (16, .union 1553 391), (46, .union 1554 386), (24, .union 1554 387), (15, .union 1554 389),
  (9, .union 1555 388), (85, .union 1556 388), (9, .union 1557 385), (9, .union 1558 388), (121, .union 1560 386),
  (32, .union 1560 388), (92, .union 1561 385), (35, .union 1562 102), (57, .union 1562 389), (2, .union 1563 113),
  (42, .union 1564 385), (50, .union 1564 390), (2, .union 1565 98), (2, .union 1566 113), (40, .union 1600 7),
  (62, .union 1600 385), (27, .union 1600 388), (85, .union 1601 391), (34, .union 1602 385), (50, .union 1602 388),
  (9, .union 1603 481), (85, .union 1604 390), (9, .union 1605 389), (9, .union 1606 7), (145, .union 1632 389),
  (92, .union 1633 390), (9, .union 1634 386), (83, .union 1634 449), (2, .union 1635 113), (63, .union 1636 387),
  (14, .union 1636 388), (2, .union 1637 113), (2, .union 1638 113), (84, .union 1920 29), (14, .union 1920 31),
  (92, .union 1920 103), (9, .union 1920 116), (10, .union 1920 409), (16, .union 1920 412), (18, .union 1921 25),
  (5, .union 1921 30), (18, .union 1921 404), (91, .union 1921 410), (29, .union 1921 450), (8, .union 1921 1632),
  (15, .union 1921 1636), (50, .union 1922 29), (89, .union 1922 97), (44, .union 1922 101), (106, .union 1923 28),
  (3, .union 1923 102), (94, .union 1924 97), (89, .union 1924 99), (91, .union 1925 26), (18, .union 1925 101),
  (109, .union 1926 27), (5, .union 1927 98), (8, .union 1936 28), (8, .union 1984 386), (1100, .known 2047),
  (841, .known 2046), (841, .known 2045), (841, .known 2043), (1000, .known 2039), (1000, .known 2015),
  (130, .fixed 19 false), (130, .fixed 21 false), (130, .fixed 22 false), (130, .fixed 67 false), (130, .fixed 69 false),
  (130, .fixed 70 false)]

def fiveTree26Node1 : ShapeUnsat 11 fiveTree26Shape fiveTree26Fix1 :=
  .leaf fiveTree26Combo1 (lpPass_from_binaryGeneric fiveTree26Shape (shapeKnown 11 fiveTree26Shape) fiveTree26Fix1
    fiveTree26Combo1 fiveTree26Slots fiveTree26Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree26Node1

end UnionClosedBoundary.FiniteMask
