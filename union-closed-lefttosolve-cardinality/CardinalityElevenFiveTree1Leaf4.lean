import CardinalityElevenFiveTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree1Combo4 : ShapeLPCombo 11 := [
  (17, .score 0), (17, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (12, .score 5), (23, .score 9), (12, .score 10), (49, .union 97 22), (73, .union 100 19),
  (59, .union 102 13), (151, .union 105 30), (60, .union 106 23), (16, .union 107 31), (58, .union 109 22),
  (45, .union 110 22), (18, .union 114 27), (65, .union 114 109), (39, .union 117 19), (20, .union 118 105),
  (100, .union 121 114), (116, .union 124 7), (40, .union 124 11), (164, .union 515 14), (164, .union 515 21),
  (138, .union 515 25), (26, .union 515 26), (265, .union 515 28), (23, .union 515 30), (151, .union 515 97),
  (197, .union 515 100), (75, .union 515 102), (271, .union 515 104), (279, .union 515 108), (237, .union 515 112),
  (35, .union 515 113), (279, .union 515 116), (103, .union 515 119), (279, .union 515 120), (60, .union 515 123),
  (77, .union 515 125), (122, .union 515 126), (354, .union 515 127), (36, .union 518 112), (77, .union 521 113),
  (36, .union 522 98), (3, .union 522 100), (50, .union 524 25), (96, .union 524 98), (3, .union 524 105),
  (27, .union 525 124), (1, .union 526 114), (9, .union 529 118), (36, .union 530 98), (41, .union 530 124),
  (35, .union 532 26), (27, .union 533 115), (16, .union 534 106), (14, .union 536 22), (10, .union 536 102),
  (23, .union 540 99), (84, .union 540 101), (13, .union 540 107), (133, .union 608 13), (25, .union 608 22),
  (2, .union 609 104), (36, .union 609 113), (37, .union 610 26), (29, .union 612 11), (103, .union 612 122),
  (11, .union 616 29), (11, .union 616 105), (63, .union 616 118), (30, .union 616 122), (79, .union 620 29),
  (27, .union 624 14), (40, .union 624 29), (21, .union 624 109), (44, .union 624 121), (79, .union 632 515),
  (77, .union 1027 515), (71, .union 1029 515), (79, .union 1029 532), (20, .union 1030 23), (105, .union 1030 515),
  (25, .union 1030 526), (27, .union 1031 515), (150, .union 1033 515), (80, .union 1034 515), (70, .union 1034 536),
  (20, .union 1035 99), (7, .union 1035 616), (223, .union 1036 515), (80, .union 1037 515), (41, .union 1037 529),
  (6, .union 1038 19), (4, .union 1038 25), (100, .union 1038 101), (10, .union 1038 534), (121, .union 1041 515),
  (2, .union 1041 524), (27, .union 1041 529), (3, .union 1042 7), (50, .union 1042 11), (80, .union 1042 15),
  (18, .union 1042 536), (27, .union 1043 515), (14, .union 1044 106), (188, .union 1044 515), (21, .union 1044 537),
  (83, .union 1045 515), (37, .union 1045 536), (27, .union 1046 21), (93, .union 1046 515), (48, .union 1048 99),
  (42, .union 1048 102), (56, .union 1048 515), (77, .union 1048 517), (121, .union 1049 515), (121, .union 1050 515),
  (62, .union 1052 27), (32, .union 1052 98), (104, .union 1052 117), (5, .union 1052 118), (11, .union 1052 122),
  (232, .union 1120 515), (92, .union 1121 26), (39, .union 1121 515), (94, .union 1122 106), (37, .union 1122 113),
  (225, .union 1124 515), (29, .union 1125 103), (2, .union 1125 115), (47, .union 1125 118), (79, .union 1126 515),
  (225, .union 1128 515), (79, .union 1129 515), (173, .union 1130 515), (193, .union 1132 515), (225, .union 1136 515),
  (79, .union 1137 515), (193, .union 1140 515), (193, .union 1144 515), (35, .union 1537 532), (35, .union 1538 124),
  (28, .union 1540 515), (38, .union 1540 522), (43, .union 1540 1054), (99, .union 1544 110), (10, .union 1544 616),
  (61, .union 1548 515), (6, .union 1548 537), (82, .union 1552 515), (27, .union 1552 538), (45, .union 1556 29),
  (22, .union 1556 1054), (67, .union 1560 515), (78, .union 1632 515), (13, .union 1636 515), (23, .union 1640 515),
  (13, .union 1648 515), (143, .union 1920 515), (41, .union 1920 518), (27, .union 1921 515), (27, .union 1922 515),
  (142, .union 1924 515), (142, .union 1928 515), (75, .union 1932 515), (142, .union 1936 515), (189, .union 1937 515),
  (75, .union 1940 515), (75, .union 1944 515), (90, .union 2016 515), (1100, .known 2047), (645, .known 2046),
  (645, .known 2045), (865, .known 2043), (865, .known 2039), (865, .known 2031), (8422, .fixed 515 true)]

def fiveTree1Node4 : ShapeUnsat 11 fiveTree1Shape fiveTree1Fix4 :=
  .leaf fiveTree1Combo4 (lpPass_from_binaryGeneric fiveTree1Shape (shapeKnown 11 fiveTree1Shape) fiveTree1Fix4
    fiveTree1Combo4 fiveTree1Slots fiveTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree1Node4

end UnionClosedBoundary.FiniteMask
