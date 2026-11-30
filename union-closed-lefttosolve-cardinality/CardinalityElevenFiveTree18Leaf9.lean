import CardinalityElevenFiveTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Combo9 : ShapeLPCombo 11 := [
  (146, .score 0), (84, .score 1), (84, .score 2), (83, .score 3), (120, .score 5),
  (113, .score 6), (232, .score 7), (139, .score 9), (13, .union 100 11), (425, .union 104 7),
  (236, .union 106 39), (502, .union 108 99), (160, .union 113 46), (88, .union 113 106), (88, .union 113 108),
  (91, .union 116 7), (920, .union 117 106), (101, .union 118 13), (43, .union 118 105), (208, .union 121 7),
  (2245, .union 385 14), (1432, .union 385 15), (1169, .union 385 71), (1171, .union 385 75), (1171, .union 385 77),
  (1729, .union 385 78), (400, .union 385 79), (2157, .union 385 120), (1107, .union 386 43), (844, .union 387 39),
  (574, .union 392 46), (1215, .union 392 98), (685, .union 398 385), (352, .union 399 108), (2373, .union 399 112),
  (461, .union 399 118), (124, .union 416 7), (133, .union 416 11), (1272, .union 416 13), (3, .union 416 395),
  (3, .union 416 397), (114, .union 417 394), (397, .union 418 385), (680, .union 418 389), (677, .union 420 11),
  (3, .union 420 109), (397, .union 420 385), (285, .union 422 13), (25, .union 424 39), (547, .union 424 97),
  (31, .union 424 104), (394, .union 424 385), (82, .union 424 389), (288, .union 426 385), (288, .union 428 385),
  (897, .union 448 45), (3, .union 448 107), (685, .union 448 110), (572, .union 449 98), (11, .union 449 100),
  (210, .union 450 45), (931, .union 450 46), (23, .union 452 7), (626, .union 452 11), (405, .union 452 417),
  (363, .union 454 385), (368, .union 456 7), (15, .union 456 11), (15, .union 456 389), (746, .union 456 390),
  (366, .union 458 385), (366, .union 460 385), (716, .union 480 385), (34, .union 480 388), (67, .union 480 389),
  (937, .union 496 385), (2009, .union 1537 385), (73, .union 1538 122), (2370, .union 1538 385), (640, .union 1539 104),
  (1048, .union 1539 124), (322, .union 1540 47), (806, .union 1540 97), (595, .union 1540 122), (73, .union 1540 124),
  (648, .union 1540 394), (715, .union 1541 121), (972, .union 1541 385), (409, .union 1542 122), (1231, .union 1542 385),
  (605, .union 1542 393), (1031, .union 1543 385), (2445, .union 1544 385), (1035, .union 1545 100), (655, .union 1545 390),
  (2248, .union 1546 385), (7, .union 1547 385), (1026, .union 1547 388), (1568, .union 1548 385), (680, .union 1548 386),
  (343, .union 1549 124), (691, .union 1549 385), (1716, .union 1550 385), (43, .union 1551 385), (430, .union 1568 7),
  (347, .union 1568 11), (152, .union 1568 13), (643, .union 1568 394), (532, .union 1568 396), (88, .union 1568 452),
  (249, .union 1569 388), (241, .union 1569 393), (872, .union 1569 396), (1921, .union 1570 385), (634, .union 1571 385),
  (1921, .union 1572 385), (634, .union 1573 385), (1316, .union 1574 385), (1923, .union 1576 385), (637, .union 1577 385),
  (1319, .union 1578 385), (1319, .union 1580 385), (617, .union 1600 104), (803, .union 1600 105), (57, .union 1600 116),
  (764, .union 1600 385), (1007, .union 1601 116), (419, .union 1601 385), (1985, .union 1602 385), (712, .union 1603 385),
  (1985, .union 1604 385), (712, .union 1605 385), (1394, .union 1606 385), (1987, .union 1608 385), (706, .union 1609 385),
  (9, .union 1609 388), (1397, .union 1610 385), (1397, .union 1612 385), (1660, .union 1632 385), (315, .union 1633 385),
  (997, .union 1634 385), (997, .union 1636 385), (1617, .union 1640 385), (1918, .union 1648 385), (281, .union 1649 385),
  (1088, .union 1650 385), (1145, .union 1652 385), (1091, .union 1656 385), (1402, .union 1920 102), (258, .union 1920 108),
  (9, .union 1921 100), (160, .union 1921 106), (2155, .union 1921 114), (77, .union 1922 104), (920, .union 1922 115),
  (720, .union 1923 100), (844, .union 1923 101), (997, .union 1924 118), (166, .union 1925 113), (1000, .union 1928 116),
  (342, .union 1929 99), (205, .union 1929 108), (1095, .union 1929 113), (3, .union 1930 385), (3, .union 1932 7),
  (131, .union 1952 7), (469, .union 1952 388), (7, .union 1984 7), (529, .union 1984 122), (142, .union 1984 124),
  (1, .union 1984 390), (11000, .known 2047), (6940, .known 2046), (8243, .known 2045), (8243, .known 2043),
  (8248, .known 2039), (10000, .known 2031), (1556, .fixed 35 false), (1556, .fixed 37 false), (1990, .fixed 38 false),
  (1558, .fixed 41 false), (1992, .fixed 42 false), (1992, .fixed 44 false), (1606, .fixed 67 false), (1606, .fixed 69 false),
  (2040, .fixed 70 false), (1608, .fixed 73 false), (2042, .fixed 74 false), (2042, .fixed 76 false), (67845, .fixed 385 true)]

def fiveTree18Node9 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix9 :=
  .leaf fiveTree18Combo9 (lpPass_from_binaryGeneric fiveTree18Shape (shapeKnown 11 fiveTree18Shape) fiveTree18Fix9
    fiveTree18Combo9 fiveTree18Slots fiveTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree18Node9

end UnionClosedBoundary.FiniteMask
