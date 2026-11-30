import CardinalityElevenSevenTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree1Combo5 : ShapeLPCombo 11 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (8, .score 3), (8, .score 4),
  (8, .score 5), (8, .score 6), (16, .score 9), (12, .score 10), (68, .union 519 23),
  (121, .union 519 29), (97, .union 519 30), (84, .union 519 39), (121, .union 519 43), (97, .union 519 45),
  (121, .union 519 51), (82, .union 519 53), (15, .union 519 54), (71, .union 519 57), (158, .union 519 58),
  (158, .union 519 60), (84, .union 519 71), (97, .union 519 75), (121, .union 519 78), (110, .union 519 83),
  (108, .union 519 85), (158, .union 519 89), (158, .union 519 90), (71, .union 519 92), (121, .union 519 99),
  (97, .union 519 102), (139, .union 519 105), (112, .union 519 106), (91, .union 519 108), (44, .union 519 109),
  (157, .union 519 113), (158, .union 519 114), (28, .union 519 115), (44, .union 519 117), (195, .union 519 120),
  (89, .union 519 121), (89, .union 519 122), (89, .union 519 124), (15, .union 523 115), (54, .union 525 519),
  (24, .union 526 116), (30, .union 526 519), (15, .union 531 519), (38, .union 531 523), (38, .union 533 53),
  (15, .union 533 110), (2, .union 537 118), (44, .union 547 93), (54, .union 550 92), (13, .union 554 85),
  (34, .union 554 92), (44, .union 564 61), (4, .union 564 107), (24, .union 568 102), (18, .union 581 564),
  (38, .union 582 86), (38, .union 585 77), (74, .union 588 54), (20, .union 593 556), (87, .union 594 57),
  (3, .union 594 110), (44, .union 596 59), (19, .union 600 107), (7, .union 601 569), (91, .union 609 540),
  (27, .union 616 62), (7, .union 617 30), (121, .union 624 27), (7, .union 624 585), (3, .union 1031 562),
  (67, .union 1035 108), (17, .union 1037 86), (30, .union 1038 1037), (33, .union 1043 616), (10, .union 1045 547),
  (45, .union 1045 1031), (15, .union 1050 582), (91, .union 1050 610), (54, .union 1052 534), (24, .union 1062 75),
  (19, .union 1062 105), (1, .union 1062 113), (8, .union 1062 1045), (34, .union 1062 1059), (24, .union 1065 94),
  (13, .union 1065 110), (85, .union 1065 1046), (66, .union 1066 86), (57, .union 1066 537), (21, .union 1068 107),
  (46, .union 1068 579), (55, .union 1068 600), (5, .union 1073 62), (27, .union 1073 581), (91, .union 1073 586),
  (47, .union 1074 596), (7, .union 1074 602), (68, .union 1074 616), (12, .union 1076 46), (32, .union 1076 537),
  (71, .union 1076 556), (7, .union 1076 626), (7, .union 1080 570), (17, .union 1080 588), (71, .union 1080 593),
  (7, .union 1080 620), (7, .union 1080 628), (22, .union 1084 1045), (85, .union 1091 116), (17, .union 1093 30),
  (69, .union 1093 568), (24, .union 1094 45), (26, .union 1094 564), (36, .union 1094 568), (45, .union 1097 554),
  (52, .union 1097 632), (54, .union 1098 549), (6, .union 1098 553), (9, .union 1098 581), (54, .union 1098 612),
  (15, .union 1100 23), (11, .union 1100 83), (85, .union 1100 1061), (11, .union 1100 1084), (109, .union 1105 46),
  (13, .union 1105 1052), (49, .union 1106 116), (15, .union 1106 118), (7, .union 1106 572), (45, .union 1106 585),
  (7, .union 1106 618), (12, .union 1108 110), (91, .union 1108 561), (7, .union 1108 625), (13, .union 1108 1084),
  (66, .union 1112 538), (8, .union 1112 579), (45, .union 1113 1081), (45, .union 1114 553), (7, .union 1116 604),
  (38, .union 1116 1037), (84, .union 1121 15), (32, .union 1121 54), (82, .union 1122 77), (40, .union 1122 553),
  (67, .union 1124 1049), (19, .union 1128 94), (88, .union 1128 562), (52, .union 1128 1043), (16, .union 1136 1050),
  (55, .union 1545 1038), (18, .union 1546 1542), (12, .union 1548 62), (44, .union 1548 91), (19, .union 1553 118),
  (51, .union 1556 1059), (47, .union 1560 101), (46, .union 1560 106), (19, .union 1569 1035), (37, .union 1569 1553),
  (55, .union 1570 1049), (37, .union 1572 612), (18, .union 1572 1541), (74, .union 1576 101), (18, .union 1576 1539),
  (55, .union 1584 1052), (37, .union 1584 1546), (9, .union 1592 118), (55, .union 1601 519), (55, .union 1602 519),
  (55, .union 1604 519), (92, .union 1608 519), (92, .union 1616 519), (92, .union 1632 519), (9, .union 1640 519),
  (9, .union 1648 519), (188, .union 1920 519), (25, .union 1920 538), (6, .union 1920 600), (26, .union 1920 1097),
  (6, .union 1921 1121), (143, .union 1921 1136), (86, .union 1922 1112), (55, .union 1922 1124), (9, .union 1922 1624),
  (4, .union 1923 1080), (48, .union 1924 600), (46, .union 1924 1080), (55, .union 1924 1554), (4, .union 1925 519),
  (4, .union 1926 1556), (195, .union 1928 519), (58, .union 1929 519), (58, .union 1930 519), (58, .union 1932 519),
  (195, .union 1936 519), (58, .union 1937 519), (58, .union 1938 519), (58, .union 1940 519), (111, .union 1944 519),
  (195, .union 1952 519), (58, .union 1953 519), (58, .union 1954 519), (58, .union 1956 519), (111, .union 1960 519),
  (111, .union 1968 519), (195, .union 1984 519), (58, .union 1985 519), (58, .union 1986 519), (58, .union 1988 519),
  (111, .union 1992 519), (111, .union 2000 519), (111, .union 2016 519), (1100, .known 2047), (736, .known 2046),
  (736, .known 2045), (736, .known 2043), (822, .known 2039), (822, .known 2031), (822, .known 2015),
  (822, .known 1983), (112, .fixed 515 false), (112, .fixed 517 false), (112, .fixed 518 false), (141, .fixed 521 false),
  (141, .fixed 522 false), (141, .fixed 524 false), (141, .fixed 529 false), (141, .fixed 530 false), (141, .fixed 532 false),
  (170, .fixed 536 false), (141, .fixed 545 false), (141, .fixed 546 false), (141, .fixed 548 false), (170, .fixed 552 false),
  (170, .fixed 560 false), (141, .fixed 577 false), (141, .fixed 578 false), (141, .fixed 580 false), (170, .fixed 584 false),
  (170, .fixed 592 false), (170, .fixed 608 false), (137, .fixed 1027 false), (137, .fixed 1029 false), (137, .fixed 1030 false),
  (166, .fixed 1033 false), (166, .fixed 1034 false), (166, .fixed 1036 false), (166, .fixed 1041 false), (166, .fixed 1042 false),
  (166, .fixed 1044 false), (194, .fixed 1048 false), (166, .fixed 1057 false), (166, .fixed 1058 false), (166, .fixed 1060 false),
  (194, .fixed 1064 false), (194, .fixed 1072 false), (166, .fixed 1089 false), (166, .fixed 1090 false), (166, .fixed 1092 false),
  (194, .fixed 1096 false), (194, .fixed 1104 false), (194, .fixed 1120 false), (136, .fixed 7 false), (164, .fixed 11 false),
  (164, .fixed 13 false), (164, .fixed 14 false), (164, .fixed 19 false), (164, .fixed 21 false), (164, .fixed 22 false),
  (193, .fixed 25 false), (193, .fixed 26 false), (193, .fixed 28 false), (164, .fixed 35 false), (164, .fixed 37 false),
  (164, .fixed 38 false), (193, .fixed 41 false), (193, .fixed 42 false), (193, .fixed 44 false), (193, .fixed 49 false),
  (193, .fixed 50 false), (193, .fixed 52 false), (222, .fixed 56 false), (164, .fixed 67 false), (164, .fixed 69 false),
  (164, .fixed 70 false), (193, .fixed 73 false), (193, .fixed 74 false), (193, .fixed 76 false), (193, .fixed 81 false),
  (193, .fixed 82 false), (193, .fixed 84 false), (222, .fixed 88 false), (193, .fixed 97 false), (193, .fixed 98 false),
  (193, .fixed 100 false), (222, .fixed 104 false), (222, .fixed 112 false), (113, .fixed 1537 false), (113, .fixed 1538 false),
  (113, .fixed 1540 false), (142, .fixed 1544 false), (142, .fixed 1552 false), (142, .fixed 1568 false), (142, .fixed 1600 false),
  (6428, .fixed 519 true)]

def sevenTree1Node5 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix5 :=
  .leaf sevenTree1Combo5 (lpPass_from_elevenFast sevenTree1Shape (shapeKnown 11 sevenTree1Shape) sevenTree1Fix5
    sevenTree1Combo5 sevenTree1Slots sevenTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree1Node5

end UnionClosedBoundary.FiniteMask
