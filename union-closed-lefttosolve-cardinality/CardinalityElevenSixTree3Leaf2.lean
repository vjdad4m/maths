import CardinalityElevenSixTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree3Combo2 : ShapeLPCombo 11 := [
  (14, .score 0), (15, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (23, .score 9), (13, .score 10), (10, .union 27 7), (35, .union 37 26),
  (10, .union 45 11), (89, .union 45 19), (10, .union 53 7), (10, .union 57 11), (11, .union 58 7),
  (84, .union 515 13), (80, .union 515 15), (158, .union 515 21), (6, .union 515 22), (109, .union 515 25),
  (32, .union 515 26), (23, .union 515 27), (131, .union 515 28), (126, .union 515 29), (60, .union 515 30),
  (163, .union 515 38), (84, .union 515 42), (80, .union 515 43), (181, .union 515 44), (8, .union 515 45),
  (127, .union 515 46), (163, .union 515 49), (189, .union 515 52), (127, .union 515 54), (200, .union 515 56),
  (116, .union 515 58), (185, .union 515 60), (71, .union 517 25), (11, .union 517 41), (46, .union 521 11),
  (36, .union 521 53), (21, .union 522 50), (27, .union 522 52), (22, .union 524 21), (92, .union 524 22),
  (4, .union 524 26), (46, .union 529 19), (26, .union 529 41), (93, .union 532 37), (2, .union 532 42),
  (3, .union 532 56), (10, .union 536 30), (42, .union 536 39), (33, .union 536 41), (33, .union 536 57),
  (82, .union 545 13), (73, .union 546 22), (25, .union 548 14), (93, .union 548 26), (81, .union 552 14),
  (37, .union 552 30), (14, .union 560 13), (19, .union 560 30), (85, .union 560 42), (12, .union 561 29),
  (1, .union 562 14), (95, .union 1027 57), (10, .union 1027 529), (19, .union 1029 35), (38, .union 1029 39),
  (92, .union 1029 50), (15, .union 1030 27), (83, .union 1030 41), (16, .union 1030 49), (27, .union 1030 51),
  (24, .union 1031 41), (17, .union 1031 50), (80, .union 1033 23), (69, .union 1033 53), (57, .union 1034 35),
  (30, .union 1034 45), (53, .union 1034 530), (41, .union 1035 50), (11, .union 1036 11), (33, .union 1036 27),
  (85, .union 1036 28), (1, .union 1036 35), (35, .union 1036 44), (20, .union 1036 532), (46, .union 1037 7),
  (53, .union 1037 51), (52, .union 1038 37), (23, .union 1038 53), (12, .union 1038 56), (57, .union 1041 11),
  (64, .union 1041 14), (8, .union 1041 38), (21, .union 1041 530), (57, .union 1042 7), (57, .union 1042 35),
  (2, .union 1042 41), (25, .union 1042 522), (12, .union 1043 549), (29, .union 1043 556), (185, .union 1044 515),
  (1, .union 1044 537), (99, .union 1045 515), (88, .union 1046 515), (186, .union 1048 515), (99, .union 1049 515),
  (88, .union 1050 515), (231, .union 1052 515), (90, .union 1057 515), (59, .union 1057 564), (106, .union 1058 515),
  (35, .union 1058 540), (12, .union 1059 525), (12, .union 1059 533), (17, .union 1059 556), (186, .union 1060 515),
  (98, .union 1061 515), (1, .union 1061 553), (88, .union 1062 515), (186, .union 1064 515), (99, .union 1065 515),
  (88, .union 1066 515), (181, .union 1068 515), (186, .union 1072 515), (98, .union 1073 515), (1, .union 1073 550),
  (88, .union 1074 515), (146, .union 1076 515), (146, .union 1080 515), (52, .union 1537 515), (43, .union 1538 515),
  (10, .union 1539 1081), (88, .union 1540 515), (88, .union 1544 515), (3, .union 1548 1081), (17, .union 1548 1084),
  (88, .union 1552 515), (20, .union 1556 1084), (7, .union 1560 26), (13, .union 1560 1053), (15, .union 1568 515),
  (73, .union 1568 518), (20, .union 1572 1084), (14, .union 1576 1077), (6, .union 1576 1084), (13, .union 1584 1069),
  (7, .union 1584 1084), (121, .union 1984 515), (1, .union 1984 534), (1, .union 1984 537), (24, .union 1984 540),
  (59, .union 1984 568), (53, .union 1985 515), (1, .union 1986 526), (10, .union 1986 537), (1, .union 1986 538),
  (11, .union 1986 553), (1, .union 1986 554), (13, .union 1986 556), (121, .union 1988 515), (120, .union 1992 515),
  (121, .union 2000 515), (121, .union 2016 515), (1100, .known 2047), (707, .known 2046), (681, .known 2045),
  (816, .known 2043), (816, .known 2039), (816, .known 2031), (816, .known 2015), (6184, .fixed 515 true)]

def sixTree3Node2 : ShapeUnsat 11 sixTree3Shape sixTree3Fix2 :=
  .leaf sixTree3Combo2 (lpPass_from_elevenFast sixTree3Shape (shapeKnown 11 sixTree3Shape) sixTree3Fix2
    sixTree3Combo2 sixTree3Slots sixTree3Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree3Node2

end UnionClosedBoundary.FiniteMask
