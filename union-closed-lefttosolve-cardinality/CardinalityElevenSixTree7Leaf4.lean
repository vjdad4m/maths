import CardinalityElevenSixTree7Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree7Combo4 : ShapeLPCombo 11 := [
  (15, .score 0), (16, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (15, .score 6), (23, .score 9), (9, .score 10), (16, .union 71 29), (127, .union 73 22),
  (13, .union 76 19), (22, .union 82 25), (4, .union 82 29), (16, .union 83 29), (13, .union 89 7),
  (64, .union 97 26), (27, .union 99 14), (41, .union 99 23), (54, .union 101 19), (68, .union 102 11),
  (3, .union 106 29), (31, .union 113 11), (158, .union 515 14), (100, .union 515 21), (58, .union 515 22),
  (73, .union 515 25), (85, .union 515 27), (176, .union 515 28), (104, .union 515 30), (11, .union 515 31),
  (75, .union 515 67), (136, .union 515 69), (105, .union 515 70), (9, .union 515 73), (131, .union 515 74),
  (16, .union 515 75), (179, .union 515 76), (95, .union 515 77), (88, .union 515 78), (136, .union 515 81),
  (105, .union 515 82), (192, .union 515 84), (95, .union 515 85), (88, .union 515 86), (192, .union 515 88),
  (81, .union 515 89), (88, .union 515 90), (167, .union 515 92), (24, .union 515 93), (16, .union 515 94),
  (59, .union 515 97), (101, .union 515 98), (244, .union 515 100), (51, .union 515 102), (244, .union 515 104),
  (51, .union 515 106), (233, .union 515 108), (104, .union 515 109), (97, .union 515 110), (244, .union 515 112),
  (51, .union 515 114), (233, .union 515 116), (104, .union 515 117), (97, .union 515 118), (233, .union 515 120),
  (104, .union 515 121), (97, .union 515 122), (193, .union 515 124), (70, .union 518 28), (65, .union 521 97),
  (9, .union 525 114), (71, .union 536 113), (15, .union 540 99), (58, .union 540 114), (9, .union 540 115),
  (23, .union 577 515), (24, .union 578 515), (85, .union 580 26), (85, .union 584 515), (28, .union 588 515),
  (36, .union 592 26), (22, .union 592 522), (13, .union 596 13), (15, .union 596 515), (28, .union 600 515),
  (85, .union 608 21), (95, .union 616 13), (24, .union 620 515), (95, .union 624 29), (24, .union 628 515),
  (24, .union 632 515), (4, .union 1027 21), (107, .union 1027 515), (26, .union 1029 70), (35, .union 1029 98),
  (91, .union 1029 106), (16, .union 1029 592), (55, .union 1030 522), (71, .union 1030 530), (46, .union 1030 608),
  (9, .union 1031 103), (10, .union 1031 540), (5, .union 1031 608), (14, .union 1033 529), (129, .union 1033 532),
  (65, .union 1034 101), (77, .union 1034 105), (30, .union 1034 524), (9, .union 1036 106), (226, .union 1036 515),
  (9, .union 1037 107), (84, .union 1037 515), (10, .union 1037 525), (16, .union 1037 610), (32, .union 1037 612),
  (84, .union 1038 105), (37, .union 1038 114), (18, .union 1038 534), (4, .union 1038 1029), (170, .union 1041 515),
  (107, .union 1042 524), (67, .union 1042 536), (4, .union 1043 515), (22, .union 1043 609), (235, .union 1044 515),
  (33, .union 1045 25), (36, .union 1045 102), (25, .union 1045 537), (12, .union 1046 13), (29, .union 1046 29),
  (74, .union 1046 515), (18, .union 1046 526), (10, .union 1046 592), (235, .union 1048 515), (46, .union 1049 98),
  (42, .union 1049 101), (37, .union 1049 517), (4, .union 1049 1035), (20, .union 1049 1045), (69, .union 1050 13),
  (74, .union 1050 515), (222, .union 1052 515), (144, .union 1053 515), (84, .union 1054 515), (38, .union 1089 7),
  (86, .union 1089 515), (2, .union 1089 1034), (97, .union 1090 515), (25, .union 1090 533), (3, .union 1091 23),
  (182, .union 1092 515), (82, .union 1093 515), (75, .union 1094 515), (182, .union 1096 515), (82, .union 1097 515),
  (75, .union 1098 515), (154, .union 1100 515), (182, .union 1104 515), (82, .union 1105 515), (75, .union 1106 515),
  (154, .union 1108 515), (154, .union 1112 515), (227, .union 1120 515), (7, .union 1120 1027), (61, .union 1121 19),
  (86, .union 1121 515), (69, .union 1122 7), (36, .union 1122 1033), (36, .union 1122 1045), (220, .union 1124 515),
  (89, .union 1125 515), (81, .union 1126 515), (220, .union 1128 515), (89, .union 1129 515), (81, .union 1130 515),
  (177, .union 1132 515), (220, .union 1136 515), (89, .union 1137 515), (81, .union 1138 515), (177, .union 1140 515),
  (177, .union 1144 515), (8, .union 1537 7), (52, .union 1538 515), (8, .union 1538 532), (6, .union 1538 540),
  (43, .union 1539 113), (13, .union 1539 517), (7, .union 1539 518), (14, .union 1539 521), (15, .union 1539 1035),
  (128, .union 1540 515), (12, .union 1541 515), (5, .union 1542 515), (128, .union 1544 515), (12, .union 1545 515),
  (5, .union 1546 515), (16, .union 1548 113), (32, .union 1548 517), (36, .union 1548 1537), (61, .union 1552 25),
  (53, .union 1552 30), (5, .union 1552 577), (9, .union 1552 612), (5, .union 1554 525), (68, .union 1556 529),
  (6, .union 1556 530), (10, .union 1556 1041), (3, .union 1560 521), (18, .union 1560 538), (54, .union 1560 612),
  (6, .union 1560 1029), (3, .union 1560 1030), (10, .union 1564 515), (75, .union 1600 515), (54, .union 1632 15),
  (27, .union 1632 1537), (30, .union 1920 11), (40, .union 1920 23), (48, .union 1920 1031), (53, .union 1920 1035),
  (45, .union 1920 1043), (30, .union 1921 15), (54, .union 1921 515), (76, .union 1922 515), (12, .union 1923 1553),
  (172, .union 1924 515), (172, .union 1928 515), (99, .union 1932 515), (172, .union 1936 515), (99, .union 1940 515),
  (99, .union 1944 515), (89, .union 1984 515), (96, .union 2016 515), (1100, .known 2047), (677, .known 2046),
  (663, .known 2045), (845, .known 2043), (845, .known 2039), (845, .known 2031), (1000, .known 2015),
  (12462, .fixed 515 true)]

def sixTree7Node4 : ShapeUnsat 11 sixTree7Shape sixTree7Fix4 :=
  .leaf sixTree7Combo4 (lpPass_from_elevenFast sixTree7Shape (shapeKnown 11 sixTree7Shape) sixTree7Fix4
    sixTree7Combo4 sixTree7Slots sixTree7Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree7Node4

end UnionClosedBoundary.FiniteMask
