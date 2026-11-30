import CardinalityElevenSixTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree3Combo1 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (10, .score 5), (21, .score 9), (11, .score 10), (41, .union 25 22), (28, .union 35 13),
  (54, .union 35 28), (28, .union 37 25), (46, .union 37 26), (22, .union 38 26), (4, .union 41 26),
  (6, .union 44 26), (4, .union 50 11), (3, .union 51 23), (50, .union 51 44), (25, .union 52 51),
  (21, .union 57 50), (44, .union 58 45), (11, .union 561 50), (11, .union 562 29), (30, .union 1031 15),
  (2, .union 1031 27), (6, .union 1031 30), (18, .union 1031 43), (34, .union 1031 52), (30, .union 1035 19),
  (46, .union 1035 22), (14, .union 1035 56), (30, .union 1037 28), (60, .union 1037 30), (17, .union 1038 22),
  (17, .union 1038 42), (56, .union 1038 57), (47, .union 1043 53), (11, .union 1043 549), (11, .union 1043 550),
  (11, .union 1043 554), (11, .union 1043 556), (72, .union 1045 42), (17, .union 1045 49), (24, .union 1046 11),
  (30, .union 1046 23), (36, .union 1046 42), (52, .union 1049 22), (38, .union 1049 45), (8, .union 1050 21),
  (82, .union 1050 35), (13, .union 1052 14), (76, .union 1052 41), (27, .union 1059 52), (73, .union 1059 60),
  (65, .union 1061 27), (17, .union 1061 38), (18, .union 1061 58), (48, .union 1062 13), (14, .union 1062 27),
  (38, .union 1062 29), (17, .union 1065 42), (72, .union 1065 50), (11, .union 1065 568), (89, .union 1066 37),
  (11, .union 1066 564), (25, .union 1068 7), (26, .union 1068 19), (17, .union 1068 41), (17, .union 1068 52),
  (15, .union 1068 57), (54, .union 1073 38), (29, .union 1073 46), (17, .union 1073 50), (18, .union 1074 21),
  (63, .union 1074 28), (9, .union 1074 60), (11, .union 1074 553), (28, .union 1076 13), (23, .union 1076 29),
  (17, .union 1076 38), (21, .union 1076 42), (11, .union 1076 547), (53, .union 1080 38), (17, .union 1080 49),
  (17, .union 1080 50), (13, .union 1080 51), (15, .union 1537 30), (62, .union 1537 46), (22, .union 1537 50),
  (100, .union 1538 19), (9, .union 1539 52), (94, .union 1540 21), (6, .union 1540 49), (9, .union 1541 11),
  (9, .union 1542 45), (35, .union 1544 21), (64, .union 1544 26), (9, .union 1545 60), (9, .union 1546 11),
  (9, .union 1548 23), (86, .union 1552 25), (13, .union 1552 26), (9, .union 1553 58), (9, .union 1554 29),
  (9, .union 1556 39), (9, .union 1560 28), (108, .union 1568 44), (19, .union 1569 58), (19, .union 1570 23),
  (19, .union 1572 41), (19, .union 1576 7), (19, .union 1584 23), (51, .union 1984 15), (82, .union 1984 39),
  (73, .union 1984 43), (44, .union 1984 53), (8, .union 1984 56), (142, .union 1985 14), (51, .union 1986 13),
  (91, .union 1986 54), (142, .union 1988 56), (123, .union 1992 49), (19, .union 1992 52), (110, .union 2000 11),
  (33, .union 2000 52), (111, .union 2016 7), (47, .union 2016 41), (1100, .known 2047), (755, .known 2046),
  (755, .known 2045), (755, .known 2043), (755, .known 2039), (755, .known 2031), (780, .known 2015),
  (93, .fixed 515 false), (93, .fixed 517 false), (93, .fixed 518 false), (93, .fixed 521 false), (93, .fixed 522 false),
  (93, .fixed 524 false), (93, .fixed 529 false), (93, .fixed 530 false), (93, .fixed 532 false), (93, .fixed 536 false),
  (101, .fixed 545 false), (101, .fixed 546 false), (101, .fixed 548 false), (101, .fixed 552 false), (101, .fixed 560 false),
  (162, .fixed 1027 false), (162, .fixed 1029 false), (162, .fixed 1030 false), (162, .fixed 1033 false), (162, .fixed 1034 false),
  (162, .fixed 1036 false), (162, .fixed 1041 false), (162, .fixed 1042 false), (162, .fixed 1044 false), (162, .fixed 1048 false),
  (170, .fixed 1057 false), (170, .fixed 1058 false), (170, .fixed 1060 false), (170, .fixed 1064 false), (170, .fixed 1072 false)]

def sixTree3Node1 : ShapeUnsat 11 sixTree3Shape sixTree3Fix1 :=
  .leaf sixTree3Combo1 (lpPass_from_elevenFast sixTree3Shape (shapeKnown 11 sixTree3Shape) sixTree3Fix1
    sixTree3Combo1 sixTree3Slots sixTree3Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree3Node1

end UnionClosedBoundary.FiniteMask
