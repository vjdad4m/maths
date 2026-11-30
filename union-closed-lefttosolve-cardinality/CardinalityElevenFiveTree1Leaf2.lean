import CardinalityElevenFiveTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree1Combo2 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (18, .score 5), (18, .score 9), (18, .score 10), (73, .union 102 27), (5, .union 107 100),
  (7, .union 110 101), (12, .union 112 103), (12, .union 112 107), (12, .union 112 109), (86, .union 114 109),
  (12, .union 122 100), (30, .union 519 98), (61, .union 519 112), (55, .union 523 100), (37, .union 523 101),
  (82, .union 525 30), (10, .union 525 97), (5, .union 526 31), (86, .union 526 103), (91, .union 531 104),
  (41, .union 533 31), (29, .union 533 99), (22, .union 533 120), (91, .union 534 105), (91, .union 537 102),
  (33, .union 538 107), (58, .union 538 108), (44, .union 540 106), (47, .union 540 107), (86, .union 608 122),
  (59, .union 608 124), (91, .union 609 118), (90, .union 610 117), (22, .union 612 115), (69, .union 612 121),
  (76, .union 616 115), (8, .union 616 117), (7, .union 616 118), (52, .union 624 31), (39, .union 624 124),
  (27, .union 1031 27), (41, .union 1031 104), (23, .union 1031 120), (91, .union 1035 101), (91, .union 1037 99),
  (91, .union 1038 100), (83, .union 1043 108), (9, .union 1043 116), (10, .union 1045 30), (81, .union 1045 114),
  (91, .union 1046 120), (4, .union 1049 114), (87, .union 1049 116), (17, .union 1050 112), (75, .union 1050 116),
  (91, .union 1052 23), (69, .union 1120 15), (40, .union 1120 23), (36, .union 1120 30), (90, .union 1121 106),
  (54, .union 1122 27), (36, .union 1122 101), (14, .union 1124 27), (40, .union 1124 99), (37, .union 1124 106),
  (91, .union 1128 113), (91, .union 1136 110), (83, .union 1537 97), (83, .union 1538 97), (11, .union 1539 30),
  (83, .union 1540 98), (11, .union 1541 113), (11, .union 1542 104), (31, .union 1544 97), (52, .union 1544 98),
  (11, .union 1545 104), (11, .union 1546 120), (11, .union 1548 104), (83, .union 1552 112), (11, .union 1553 99),
  (11, .union 1554 104), (4, .union 1556 27), (7, .union 1556 102), (11, .union 1560 113), (11, .union 1632 112),
  (103, .union 1920 15), (20, .union 1920 105), (24, .union 1920 120), (29, .union 1920 121), (45, .union 1921 100),
  (58, .union 1921 113), (42, .union 1922 98), (60, .union 1922 105), (41, .union 1924 23), (31, .union 1924 104),
  (30, .union 1924 108), (103, .union 1928 29), (69, .union 1936 29), (34, .union 1936 30), (1100, .known 2047),
  (808, .known 2046), (808, .known 2045), (808, .known 2043), (808, .known 2039), (808, .known 2031),
  (146, .fixed 515 false), (146, .fixed 517 false), (146, .fixed 518 false), (146, .fixed 521 false), (146, .fixed 522 false),
  (146, .fixed 524 false), (146, .fixed 529 false), (146, .fixed 530 false), (146, .fixed 532 false), (146, .fixed 536 false),
  (146, .fixed 1027 false), (146, .fixed 1029 false), (146, .fixed 1030 false), (146, .fixed 1033 false), (146, .fixed 1034 false),
  (146, .fixed 1036 false), (146, .fixed 1041 false), (146, .fixed 1042 false), (146, .fixed 1044 false), (146, .fixed 1048 false),
  (208, .fixed 7 false), (208, .fixed 11 false), (208, .fixed 13 false), (208, .fixed 14 false), (208, .fixed 19 false),
  (208, .fixed 21 false), (208, .fixed 22 false), (208, .fixed 25 false), (208, .fixed 26 false), (208, .fixed 28 false)]

def fiveTree1Node2 : ShapeUnsat 11 fiveTree1Shape fiveTree1Fix2 :=
  .leaf fiveTree1Combo2 (lpPass_from_binaryGeneric fiveTree1Shape (shapeKnown 11 fiveTree1Shape) fiveTree1Fix2
    fiveTree1Combo2 fiveTree1Slots fiveTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree1Node2

end UnionClosedBoundary.FiniteMask
