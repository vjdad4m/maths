import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Combo5 : ShapeLPCombo 11 := [
  (84, .score 0), (84, .score 1), (84, .score 2), (84, .score 3), (171, .score 5),
  (123, .score 6), (188, .score 7), (183, .score 9), (1182, .union 71 43), (91, .union 113 106),
  (223, .union 114 15), (832, .union 115 46), (91, .union 116 106), (91, .union 117 105), (385, .union 118 77),
  (91, .union 118 115), (1530, .union 387 120), (197, .union 389 78), (237, .union 391 45), (365, .union 391 46),
  (494, .union 393 79), (783, .union 396 75), (71, .union 398 78), (15, .union 399 43), (609, .union 417 398),
  (647, .union 418 397), (65, .union 418 398), (461, .union 424 79), (334, .union 424 391), (175, .union 426 398),
  (208, .union 428 395), (224, .union 449 15), (429, .union 449 47), (314, .union 449 71), (221, .union 450 418),
  (107, .union 452 397), (243, .union 452 398), (407, .union 454 417), (221, .union 456 424), (314, .union 457 451),
  (734, .union 458 420), (72, .union 460 120), (221, .union 480 449), (24, .union 480 451), (420, .union 480 457),
  (83, .union 496 75), (916, .union 1539 45), (671, .union 1539 121), (258, .union 1539 124), (252, .union 1541 121),
  (923, .union 1541 122), (462, .union 1541 394), (208, .union 1541 421), (510, .union 1542 393), (1336, .union 1542 394),
  (270, .union 1543 124), (9, .union 1543 396), (208, .union 1543 419), (734, .union 1543 453), (1226, .union 1545 456),
  (619, .union 1545 496), (890, .union 1546 39), (955, .union 1546 395), (474, .union 1547 77), (108, .union 1547 393),
  (410, .union 1547 397), (229, .union 1547 451), (1336, .union 1548 389), (228, .union 1548 391), (282, .union 1548 420),
  (762, .union 1549 75), (208, .union 1549 422), (686, .union 1550 393), (208, .union 1550 425), (327, .union 1550 454),
  (178, .union 1551 399), (84, .union 1551 418), (1064, .union 1569 78), (503, .union 1570 77), (397, .union 1570 460),
  (266, .union 1571 15), (296, .union 1572 78), (767, .union 1572 390), (266, .union 1573 15), (266, .union 1574 77),
  (1031, .union 1576 390), (33, .union 1576 426), (266, .union 1577 396), (266, .union 1578 389), (266, .union 1580 460),
  (268, .union 1601 387), (1226, .union 1601 450), (755, .union 1602 105), (229, .union 1602 116), (259, .union 1602 449),
  (251, .union 1602 1549), (624, .union 1603 112), (168, .union 1603 451), (664, .union 1604 106), (284, .union 1604 112),
  (546, .union 1604 114), (752, .union 1605 112), (40, .union 1605 117), (792, .union 1606 108), (132, .union 1608 71),
  (284, .union 1608 112), (740, .union 1608 396), (338, .union 1608 452), (792, .union 1609 117), (792, .union 1610 116),
  (234, .union 1612 39), (162, .union 1612 114), (396, .union 1612 124), (476, .union 1632 15), (73, .union 1632 39),
  (164, .union 1632 1570), (760, .union 1648 452), (525, .union 1920 15), (692, .union 1920 99), (447, .union 1920 118),
  (154, .union 1921 99), (846, .union 1921 101), (510, .union 1922 113), (490, .union 1922 116), (1000, .union 1924 113),
  (275, .union 1928 102), (54, .union 1928 108), (670, .union 1928 114), (45, .union 1952 45), (571, .union 1984 102),
  (11000, .known 2047), (8238, .known 2046), (8238, .known 2045), (8238, .known 2043), (8238, .known 2039),
  (10000, .known 2031), (1630, .fixed 35 false), (1630, .fixed 37 false), (1630, .fixed 38 false), (1630, .fixed 41 false),
  (1630, .fixed 42 false), (1630, .fixed 44 false), (1965, .fixed 67 false), (1965, .fixed 69 false), (1965, .fixed 70 false),
  (1965, .fixed 73 false), (1965, .fixed 74 false), (1965, .fixed 76 false), (2097, .fixed 385 false), (2097, .fixed 386 false),
  (2097, .fixed 388 false), (2097, .fixed 392 false), (2134, .fixed 1537 false), (2134, .fixed 1538 false), (2134, .fixed 1540 false),
  (2134, .fixed 1544 false), (2238, .fixed 7 false), (2238, .fixed 11 false), (2238, .fixed 13 false), (2238, .fixed 14 false),
  (1357, .fixed 97 false), (1357, .fixed 98 false), (1357, .fixed 100 false), (1357, .fixed 104 false), (1489, .fixed 416 false),
  (1824, .fixed 448 false), (1526, .fixed 1568 false), (1861, .fixed 1600 false)]

def fiveTree18Node5 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix5 :=
  .leaf fiveTree18Combo5 (lpPass_from_binaryGeneric fiveTree18Shape (shapeKnown 11 fiveTree18Shape) fiveTree18Fix5
    fiveTree18Combo5 fiveTree18Slots fiveTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree18Node5

end UnionClosedBoundary.FiniteMask
