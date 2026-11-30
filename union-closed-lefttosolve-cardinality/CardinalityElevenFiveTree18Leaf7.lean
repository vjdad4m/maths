import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Combo7 : ShapeLPCombo 11 := [
  (13, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (20, .score 5),
  (20, .score 6), (14, .score 7), (14, .score 9), (31, .union 97 39), (47, .union 97 43),
  (42, .union 97 45), (137, .union 97 46), (77, .union 97 71), (61, .union 97 75), (85, .union 97 77),
  (110, .union 97 78), (19, .union 102 97), (19, .union 106 97), (11, .union 108 98), (121, .union 112 15),
  (38, .union 114 15), (42, .union 114 45), (42, .union 116 15), (38, .union 116 43), (12, .union 118 97),
  (24, .union 390 75), (36, .union 393 390), (61, .union 394 391), (8, .union 397 71), (80, .union 397 120),
  (154, .union 398 393), (344, .union 399 97), (137, .union 418 97), (137, .union 420 395), (2, .union 422 15),
  (137, .union 424 97), (30, .union 448 100), (85, .union 449 97), (75, .union 450 397), (45, .union 450 416),
  (18, .union 451 396), (18, .union 453 394), (68, .union 456 387), (56, .union 456 391), (8, .union 457 394),
  (23, .union 460 428), (2, .union 480 395), (17, .union 480 450), (12, .union 496 456), (203, .union 1539 97),
  (18, .union 1541 419), (13, .union 1541 428), (136, .union 1541 448), (19, .union 1541 460), (12, .union 1542 122),
  (29, .union 1542 390), (30, .union 1542 416), (85, .union 1542 417), (18, .union 1542 421), (82, .union 1542 458),
  (98, .union 1543 394), (18, .union 1543 425), (46, .union 1543 428), (18, .union 1545 47), (165, .union 1545 97),
  (21, .union 1545 454), (256, .union 1546 97), (57, .union 1547 104), (105, .union 1547 452), (1, .union 1547 456),
  (54, .union 1548 39), (18, .union 1548 79), (12, .union 1548 124), (82, .union 1548 396), (33, .union 1548 452),
  (40, .union 1548 460), (80, .union 1549 422), (90, .union 1550 416), (82, .union 1550 426), (55, .union 1550 454),
  (27, .union 1551 78), (23, .union 1551 395), (92, .union 1568 389), (73, .union 1568 398), (85, .union 1569 396),
  (36, .union 1570 389), (12, .union 1570 390), (46, .union 1570 391), (44, .union 1570 1551), (18, .union 1571 390),
  (51, .union 1572 387), (68, .union 1572 390), (18, .union 1573 394), (75, .union 1574 389), (7, .union 1574 454),
  (84, .union 1576 387), (53, .union 1576 394), (18, .union 1577 1541), (82, .union 1578 1549), (82, .union 1580 97),
  (122, .union 1600 97), (44, .union 1600 100), (5, .union 1601 97), (27, .union 1601 113), (52, .union 1601 390),
  (44, .union 1602 97), (63, .union 1602 98), (17, .union 1602 104), (14, .union 1602 393), (18, .union 1603 1548),
  (137, .union 1604 97), (18, .union 1605 97), (82, .union 1606 97), (83, .union 1608 97), (19, .union 1608 390),
  (36, .union 1608 396), (8, .union 1609 108), (10, .union 1609 457), (82, .union 1610 97), (82, .union 1612 97),
  (19, .union 1632 1572), (12, .union 1648 97), (256, .union 1920 97), (86, .union 1921 97), (227, .union 1922 97),
  (95, .union 1923 97), (227, .union 1924 97), (95, .union 1925 97), (200, .union 1926 97), (227, .union 1928 97),
  (95, .union 1929 97), (171, .union 1930 97), (253, .union 1932 97), (47, .union 1952 97), (35, .union 1952 396),
  (6, .union 1984 97), (76, .union 1984 1921), (1100, .known 2047), (734, .known 2046), (858, .known 2045),
  (858, .known 2043), (858, .known 2039), (1000, .known 2031), (124, .fixed 35 false), (124, .fixed 37 false),
  (165, .fixed 38 false), (124, .fixed 41 false), (165, .fixed 42 false), (165, .fixed 44 false), (124, .fixed 67 false),
  (124, .fixed 69 false), (165, .fixed 70 false), (124, .fixed 73 false), (165, .fixed 74 false), (165, .fixed 76 false),
  (217, .fixed 385 false), (258, .fixed 386 false), (258, .fixed 388 false), (258, .fixed 392 false), (217, .fixed 1537 false),
  (258, .fixed 1538 false), (258, .fixed 1540 false), (258, .fixed 1544 false), (217, .fixed 7 false), (217, .fixed 11 false),
  (217, .fixed 13 false), (258, .fixed 14 false), (4671, .fixed 97 true)]

def fiveTree18Node7 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix7 :=
  .leaf fiveTree18Combo7 (lpPass_from_binaryGeneric fiveTree18Shape (shapeKnown 11 fiveTree18Shape) fiveTree18Fix7
    fiveTree18Combo7 fiveTree18Slots fiveTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree18Node7

end UnionClosedBoundary.FiniteMask
