import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo21 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (25, .score 4), (8, .score 5),
  (16, .score 7), (16, .score 8), (7, .score 9), (7, .score 10), (53, .union 176 135),
  (54, .union 184 135), (57, .union 263 22), (3, .union 263 51), (81, .union 263 53), (12, .union 291 277),
  (56, .union 312 291), (26, .union 391 37), (206, .union 400 7), (123, .union 400 19), (100, .union 400 21),
  (75, .union 400 22), (96, .union 400 23), (166, .union 400 35), (133, .union 400 37), (248, .union 400 38),
  (245, .union 400 39), (120, .union 400 49), (120, .union 400 50), (120, .union 400 52), (34, .union 400 54),
  (14, .union 400 55), (146, .union 400 56), (140, .union 400 57), (140, .union 400 58), (87, .union 400 59),
  (140, .union 400 60), (87, .union 400 61), (87, .union 400 62), (8, .union 400 63), (10, .union 400 147),
  (10, .union 400 149), (10, .union 400 150), (159, .union 400 163), (90, .union 400 165), (110, .union 400 167),
  (12, .union 400 275), (102, .union 400 293), (43, .union 400 294), (112, .union 400 295), (30, .union 400 387),
  (65, .union 400 389), (90, .union 400 390), (115, .union 416 400), (74, .union 417 400), (74, .union 418 400),
  (74, .union 420 400), (25, .union 440 389), (256, .union 519 400), (43, .union 531 400), (91, .union 533 400),
  (91, .union 534 400), (27, .union 535 400), (240, .union 547 400), (240, .union 549 400), (240, .union 550 400),
  (209, .union 551 400), (25, .union 561 400), (38, .union 562 400), (7, .union 562 422), (44, .union 564 35),
  (31, .union 564 400), (135, .union 568 400), (81, .union 569 400), (81, .union 570 400), (81, .union 572 400),
  (121, .union 643 400), (48, .union 643 531), (54, .union 645 400), (115, .union 645 560), (47, .union 646 387),
  (123, .union 646 400), (123, .union 647 400), (5, .union 657 37), (5, .union 660 19), (33, .union 672 21),
  (5, .union 672 658), (153, .union 673 400), (140, .union 674 400), (104, .union 675 400), (153, .union 676 400),
  (104, .union 677 400), (104, .union 678 400), (43, .union 771 291), (128, .union 771 400), (166, .union 773 400),
  (97, .union 774 400), (60, .union 775 400), (56, .union 784 400), (172, .union 800 400), (6, .union 800 785),
  (155, .union 801 400), (155, .union 802 400), (148, .union 803 400), (148, .union 804 400), (7, .union 804 784),
  (106, .union 805 400), (106, .union 806 400), (63, .union 896 400), (1, .union 896 786), (85, .union 897 400),
  (85, .union 898 400), (18, .union 899 400), (85, .union 900 400), (19, .union 901 672), (29, .union 928 400),
  (7, .union 928 421), (256, .union 1031 400), (72, .union 1043 774), (19, .union 1043 902), (91, .union 1045 672),
  (14, .union 1046 674), (28, .union 1046 775), (27, .union 1047 679), (240, .union 1059 400), (240, .union 1061 400),
  (240, .union 1062 400), (209, .union 1063 400), (61, .union 1072 656), (29, .union 1072 672), (26, .union 1073 400),
  (17, .union 1073 562), (33, .union 1073 928), (25, .union 1074 400), (6, .union 1074 788), (31, .union 1076 400),
  (5, .union 1076 786), (38, .union 1076 912), (135, .union 1080 400), (81, .union 1081 400), (81, .union 1082 400),
  (81, .union 1084 400), (139, .union 1155 400), (30, .union 1155 896), (169, .union 1157 400), (120, .union 1158 400),
  (49, .union 1158 1046), (123, .union 1159 400), (61, .union 1168 400), (5, .union 1169 19), (177, .union 1184 400),
  (153, .union 1185 400), (153, .union 1186 400), (104, .union 1187 400), (147, .union 1188 400), (7, .union 1188 419),
  (104, .union 1189 400), (104, .union 1190 400), (171, .union 1283 400), (49, .union 1285 166), (122, .union 1285 400),
  (171, .union 1286 400), (38, .union 1287 165), (87, .union 1287 400), (25, .union 1296 400), (37, .union 1296 775),
  (6, .union 1297 400), (5, .union 1298 773), (154, .union 1313 400), (155, .union 1314 400), (106, .union 1315 400),
  (155, .union 1316 400), (106, .union 1317 400), (106, .union 1318 400), (39, .union 1408 35), (85, .union 1408 37),
  (85, .union 1409 400), (85, .union 1410 400), (18, .union 1411 165), (85, .union 1412 400), (19, .union 1413 400),
  (19, .union 1414 400), (6, .union 1424 1300), (24, .union 1440 7), (20, .union 1440 56), (24, .union 1440 400),
  (250, .union 1539 400), (250, .union 1541 400), (250, .union 1542 400), (222, .union 1543 400), (58, .union 1552 400),
  (66, .union 1552 1312), (85, .union 1553 400), (85, .union 1554 400), (20, .union 1555 400), (85, .union 1556 1312),
  (20, .union 1557 400), (20, .union 1558 1312), (77, .union 1568 51), (47, .union 1568 54), (115, .union 1568 400),
  (234, .union 1569 400), (234, .union 1570 400), (202, .union 1571 400), (234, .union 1572 400), (202, .union 1573 400),
  (202, .union 1574 400), (144, .union 1575 400), (35, .union 1584 291), (35, .union 1584 294), (1, .union 1585 899),
  (1, .union 1586 1313), (1, .union 1588 1298), (74, .union 1592 400), (176, .union 1664 400), (3, .union 1664 774),
  (7, .union 1664 1312), (164, .union 1665 400), (35, .union 1666 263), (122, .union 1666 400), (5, .union 1666 1170),
  (2, .union 1666 1411), (86, .union 1667 400), (30, .union 1667 896), (11, .union 1668 291), (153, .union 1668 400),
  (116, .union 1669 400), (5, .union 1670 291), (106, .union 1670 400), (5, .union 1670 1172), (42, .union 1671 400),
  (24, .union 1696 293), (111, .union 1696 400), (13, .union 1696 562), (97, .union 1697 400), (97, .union 1698 400),
  (97, .union 1700 400), (31, .union 1792 7), (68, .union 1792 135), (12, .union 1792 278), (50, .union 1792 561),
  (26, .union 1792 1072), (83, .union 1793 294), (14, .union 1793 387), (69, .union 1793 400), (54, .union 1794 304),
  (111, .union 1794 400), (118, .union 1795 400), (165, .union 1796 400), (30, .union 1797 166), (88, .union 1797 400),
  (118, .union 1798 400), (75, .union 1799 400), (1, .union 1808 165), (35, .union 1824 166), (115, .union 1824 400),
  (99, .union 1825 400), (99, .union 1826 400), (99, .union 1828 400), (35, .union 1920 293), (44, .union 1920 1074),
  (12, .union 1921 432), (13, .union 1922 165), (13, .union 1924 432), (45, .union 1936 166), (86, .union 1984 400),
  (6, .union 1985 400), (6, .union 1986 400), (6, .union 1988 400), (1100, .known 2047), (861, .known 2046),
  (861, .known 2045), (861, .known 2043), (1000, .known 2039), (1000, .known 1983), (65, .fixed 145 false),
  (65, .fixed 146 false), (65, .fixed 148 false), (181, .fixed 161 false), (181, .fixed 162 false), (181, .fixed 164 false),
  (67, .fixed 273 false), (67, .fixed 274 false), (67, .fixed 276 false), (183, .fixed 289 false), (183, .fixed 290 false),
  (183, .fixed 292 false), (128, .fixed 529 false), (128, .fixed 530 false), (128, .fixed 532 false), (244, .fixed 545 false),
  (244, .fixed 546 false), (244, .fixed 548 false), (128, .fixed 1041 false), (128, .fixed 1042 false), (128, .fixed 1044 false),
  (244, .fixed 1057 false), (244, .fixed 1058 false), (244, .fixed 1060 false), (128, .fixed 385 false), (128, .fixed 386 false),
  (128, .fixed 388 false), (189, .fixed 641 false), (189, .fixed 642 false), (189, .fixed 644 false), (191, .fixed 769 false),
  (191, .fixed 770 false), (191, .fixed 772 false), (189, .fixed 1153 false), (189, .fixed 1154 false), (189, .fixed 1156 false),
  (191, .fixed 1281 false), (191, .fixed 1282 false), (191, .fixed 1284 false), (252, .fixed 1537 false), (252, .fixed 1538 false),
  (252, .fixed 1540 false), (194, .fixed 131 false), (194, .fixed 133 false), (194, .fixed 134 false), (195, .fixed 259 false),
  (195, .fixed 261 false), (195, .fixed 262 false), (256, .fixed 515 false), (256, .fixed 517 false), (256, .fixed 518 false),
  (256, .fixed 1027 false), (256, .fixed 1029 false), (256, .fixed 1030 false), (19156, .fixed 400 true)]

def fiveTree35Node21 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix21 :=
  .leaf fiveTree35Combo21 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix21
    fiveTree35Combo21 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node21

end UnionClosedBoundary.FiniteMask
