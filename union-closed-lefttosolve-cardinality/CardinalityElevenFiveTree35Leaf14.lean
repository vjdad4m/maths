import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo14 : ShapeLPCombo 11 := [
  (13, .score 0), (7, .score 1), (7, .score 2), (18, .score 4), (10, .score 5),
  (14, .score 7), (14, .score 8), (8, .score 9), (8, .score 10), (12, .union 53 23),
  (21, .union 135 23), (51, .union 135 53), (42, .union 135 54), (20, .union 180 57), (63, .union 184 51),
  (13, .union 184 57), (36, .union 184 150), (4, .union 184 163), (45, .union 306 293), (58, .union 401 23),
  (73, .union 401 39), (75, .union 401 54), (93, .union 401 57), (181, .union 401 58), (65, .union 401 59),
  (181, .union 401 60), (65, .union 401 61), (133, .union 401 62), (27, .union 401 147), (27, .union 401 149),
  (96, .union 401 163), (100, .union 401 165), (155, .union 401 166), (53, .union 401 178), (54, .union 401 186),
  (54, .union 401 188), (27, .union 401 275), (27, .union 401 277), (81, .union 401 278), (87, .union 401 291),
  (55, .union 401 293), (155, .union 401 294), (53, .union 401 308), (116, .union 401 312), (54, .union 401 314),
  (54, .union 401 316), (64, .union 401 387), (64, .union 401 389), (119, .union 401 390), (17, .union 402 401),
  (17, .union 404 401), (36, .union 417 401), (64, .union 418 401), (91, .union 420 401), (184, .union 519 401),
  (35, .union 533 167), (12, .union 535 263), (155, .union 547 401), (155, .union 549 401), (210, .union 550 401),
  (102, .union 551 401), (6, .union 561 401), (14, .union 561 534), (108, .union 562 401), (108, .union 564 401),
  (44, .union 566 401), (171, .union 568 401), (54, .union 569 401), (121, .union 570 401), (121, .union 572 401),
  (72, .union 643 401), (47, .union 643 534), (46, .union 645 401), (174, .union 646 401), (17, .union 657 401),
  (91, .union 673 401), (123, .union 674 401), (7, .union 676 401), (23, .union 677 401), (90, .union 678 401),
  (42, .union 696 401), (29, .union 771 39), (90, .union 771 401), (117, .union 773 401), (45, .union 774 150),
  (14, .union 774 291), (58, .union 775 401), (17, .union 785 401), (72, .union 786 658), (91, .union 801 401),
  (65, .union 802 401), (23, .union 803 401), (146, .union 804 401), (23, .union 805 401), (90, .union 806 401),
  (44, .union 816 401), (42, .union 824 401), (104, .union 897 401), (110, .union 898 401), (110, .union 900 401),
  (12, .union 902 401), (8, .union 912 401), (81, .union 928 401), (12, .union 932 401), (181, .union 1031 401),
  (2, .union 1031 773), (81, .union 1043 802), (12, .union 1047 660), (155, .union 1059 401), (155, .union 1061 401),
  (210, .union 1062 401), (102, .union 1063 401), (53, .union 1073 401), (23, .union 1074 674), (44, .union 1074 688),
  (35, .union 1074 902), (27, .union 1076 418), (22, .union 1076 534), (33, .union 1076 561), (23, .union 1076 676),
  (44, .union 1078 401), (171, .union 1080 401), (54, .union 1081 401), (121, .union 1082 401), (121, .union 1084 401),
  (63, .union 1155 39), (43, .union 1155 401), (119, .union 1157 401), (174, .union 1158 401), (56, .union 1159 401),
  (1, .union 1159 1046), (17, .union 1169 401), (23, .union 1172 675), (91, .union 1185 401), (146, .union 1186 401),
  (10, .union 1187 135), (13, .union 1187 180), (146, .union 1188 401), (4, .union 1189 401), (19, .union 1189 534),
  (90, .union 1190 401), (44, .union 1200 401), (42, .union 1208 401), (119, .union 1283 401), (119, .union 1285 401),
  (15, .union 1286 401), (23, .union 1286 422), (28, .union 1286 660), (81, .union 1286 1045), (27, .union 1286 1170),
  (43, .union 1287 774), (17, .union 1297 401), (34, .union 1298 1170), (14, .union 1298 1287), (72, .union 1300 774),
  (46, .union 1313 401), (146, .union 1314 401), (23, .union 1315 401), (146, .union 1316 401), (23, .union 1317 401),
  (90, .union 1318 401), (44, .union 1328 401), (42, .union 1336 401), (55, .union 1409 401), (110, .union 1410 401),
  (35, .union 1412 295), (34, .union 1412 401), (17, .union 1412 1298), (13, .union 1414 1155), (8, .union 1424 401),
  (36, .union 1440 401), (45, .union 1440 1313), (4, .union 1442 401), (7, .union 1442 1074), (12, .union 1444 930),
  (174, .union 1539 401), (174, .union 1541 401), (229, .union 1542 401), (125, .union 1543 401), (37, .union 1553 1172),
  (116, .union 1554 676), (12, .union 1554 1170), (58, .union 1556 647), (12, .union 1556 788), (24, .union 1556 1412),
  (33, .union 1556 1414), (67, .union 1558 401), (146, .union 1569 401), (201, .union 1570 401), (90, .union 1571 401),
  (201, .union 1572 401), (90, .union 1573 401), (157, .union 1574 401), (7, .union 1575 401), (64, .union 1584 401),
  (35, .union 1584 1553), (33, .union 1586 660), (25, .union 1588 1046), (7, .union 1588 1298), (110, .union 1592 401),
  (110, .union 1665 1046), (8, .union 1666 306), (144, .union 1666 401), (13, .union 1666 788), (46, .union 1667 531),
  (117, .union 1668 263), (48, .union 1668 788), (23, .union 1669 401), (23, .union 1669 534), (113, .union 1670 401),
  (63, .union 1680 401), (4, .union 1696 135), (132, .union 1696 401), (12, .union 1697 401), (79, .union 1698 401),
  (79, .union 1700 401), (110, .union 1793 401), (44, .union 1794 401), (35, .union 1794 531), (74, .union 1794 645),
  (12, .union 1794 1172), (46, .union 1795 401), (165, .union 1796 401), (46, .union 1797 401), (20, .union 1798 180),
  (93, .union 1798 401), (13, .union 1808 401), (47, .union 1808 533), (2, .union 1808 1076), (136, .union 1824 401),
  (12, .union 1825 534), (79, .union 1826 401), (79, .union 1828 401), (100, .union 1920 401), (35, .union 1922 401),
  (35, .union 1924 401), (112, .union 1984 401), (32, .union 1986 401), (32, .union 1988 401), (1100, .known 2047),
  (725, .known 2046), (853, .known 2045), (853, .known 2043), (1000, .known 2039), (1000, .known 1983),
  (81, .fixed 145 false), (123, .fixed 146 false), (123, .fixed 148 false), (138, .fixed 161 false), (181, .fixed 162 false),
  (181, .fixed 164 false), (81, .fixed 273 false), (123, .fixed 274 false), (123, .fixed 276 false), (138, .fixed 289 false),
  (181, .fixed 290 false), (181, .fixed 292 false), (123, .fixed 529 false), (166, .fixed 530 false), (166, .fixed 532 false),
  (181, .fixed 545 false), (224, .fixed 546 false), (224, .fixed 548 false), (123, .fixed 1041 false), (166, .fixed 1042 false),
  (166, .fixed 1044 false), (181, .fixed 1057 false), (224, .fixed 1058 false), (224, .fixed 1060 false), (110, .fixed 385 false),
  (153, .fixed 386 false), (153, .fixed 388 false), (153, .fixed 641 false), (196, .fixed 642 false), (196, .fixed 644 false),
  (153, .fixed 769 false), (196, .fixed 770 false), (196, .fixed 772 false), (153, .fixed 1153 false), (196, .fixed 1154 false),
  (196, .fixed 1156 false), (153, .fixed 1281 false), (196, .fixed 1282 false), (196, .fixed 1284 false), (196, .fixed 1537 false),
  (238, .fixed 1538 false), (238, .fixed 1540 false), (160, .fixed 131 false), (160, .fixed 133 false), (203, .fixed 134 false),
  (160, .fixed 259 false), (160, .fixed 261 false), (203, .fixed 262 false), (203, .fixed 515 false), (203, .fixed 517 false),
  (246, .fixed 518 false), (203, .fixed 1027 false), (203, .fixed 1029 false), (246, .fixed 1030 false), (73, .fixed 400 false),
  (131, .fixed 416 false), (116, .fixed 656 false), (174, .fixed 672 false), (116, .fixed 784 false), (174, .fixed 800 false),
  (116, .fixed 1168 false), (174, .fixed 1184 false), (116, .fixed 1296 false), (174, .fixed 1312 false), (159, .fixed 1552 false),
  (216, .fixed 1568 false), (131, .fixed 19 false), (131, .fixed 21 false), (174, .fixed 22 false), (188, .fixed 35 false),
  (188, .fixed 37 false), (231, .fixed 38 false), (146, .fixed 896 false), (146, .fixed 1408 false), (188, .fixed 1664 false),
  (188, .fixed 1792 false), (101, .fixed 176 false), (101, .fixed 304 false), (144, .fixed 560 false), (144, .fixed 1072 false),
  (109, .fixed 49 false), (152, .fixed 50 false), (152, .fixed 52 false), (210, .fixed 7 false), (201, .fixed 56 false),
  (13231, .fixed 401 true)]

def fiveTree35Node14 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix14 :=
  .leaf fiveTree35Combo14 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix14
    fiveTree35Combo14 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node14

end UnionClosedBoundary.FiniteMask
