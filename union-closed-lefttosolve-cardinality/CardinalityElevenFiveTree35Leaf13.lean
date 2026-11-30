import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo13 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (9, .score 2), (18, .score 4), (11, .score 5),
  (16, .score 7), (9, .score 8), (8, .score 9), (9, .score 10), (25, .union 57 39),
  (72, .union 62 61), (52, .union 135 57), (68, .union 147 23), (106, .union 147 39), (49, .union 147 51),
  (68, .union 147 53), (68, .union 147 54), (62, .union 147 57), (164, .union 147 60), (33, .union 147 63),
  (34, .union 147 135), (68, .union 163 147), (53, .union 165 58), (65, .union 166 58), (6, .union 166 147),
  (4, .union 177 147), (4, .union 178 147), (22, .union 180 147), (6, .union 184 57), (94, .union 184 147),
  (16, .union 188 147), (150, .union 263 147), (68, .union 275 147), (132, .union 291 147), (150, .union 293 147),
  (150, .union 294 147), (68, .union 305 147), (68, .union 306 147), (86, .union 308 147), (164, .union 312 147),
  (72, .union 313 147), (72, .union 314 147), (2, .union 432 387), (109, .union 519 147), (27, .union 519 387),
  (18, .union 531 519), (60, .union 534 390), (80, .union 549 316), (42, .union 550 533), (60, .union 551 147),
  (15, .union 561 550), (43, .union 562 533), (105, .union 568 389), (16, .union 568 440), (47, .union 569 550),
  (31, .union 569 564), (20, .union 570 432), (57, .union 570 561), (15, .union 572 387), (54, .union 572 531),
  (31, .union 572 534), (91, .union 643 147), (83, .union 645 147), (22, .union 645 149), (4, .union 645 568),
  (39, .union 646 147), (22, .union 646 150), (4, .union 647 147), (4, .union 678 147), (126, .union 771 147),
  (10, .union 771 295), (117, .union 773 147), (165, .union 774 147), (41, .union 775 277), (42, .union 775 295),
  (27, .union 897 277), (37, .union 897 806), (109, .union 898 147), (128, .union 900 147), (4, .union 932 789),
  (63, .union 1031 147), (16, .union 1031 166), (50, .union 1031 549), (23, .union 1043 1031), (19, .union 1045 771),
  (35, .union 1045 806), (46, .union 1046 897), (31, .union 1046 928), (27, .union 1059 688), (100, .union 1059 824),
  (5, .union 1059 928), (13, .union 1061 912), (73, .union 1061 928), (91, .union 1062 816), (4, .union 1062 899),
  (27, .union 1062 901), (55, .union 1063 147), (55, .union 1073 803), (14, .union 1073 805), (69, .union 1074 805),
  (6, .union 1076 533), (77, .union 1076 547), (5, .union 1076 803), (42, .union 1080 387), (45, .union 1080 390),
  (29, .union 1080 562), (2, .union 1080 564), (48, .union 1080 646), (10, .union 1081 806), (10, .union 1082 1046),
  (63, .union 1082 1081), (22, .union 1084 696), (56, .union 1084 773), (87, .union 1155 147), (106, .union 1157 147),
  (72, .union 1158 147), (33, .union 1158 165), (1, .union 1283 39), (148, .union 1283 147), (3, .union 1283 295),
  (170, .union 1285 147), (58, .union 1286 147), (33, .union 1286 1045), (37, .union 1286 1061), (23, .union 1286 1200),
  (18, .union 1286 1208), (78, .union 1287 147), (4, .union 1315 790), (93, .union 1409 147), (13, .union 1409 550),
  (59, .union 1410 547), (4, .union 1410 677), (110, .union 1412 147), (3, .union 1412 550), (12, .union 1412 1336),
  (42, .union 1424 1410), (33, .union 1440 912), (46, .union 1440 1043), (4, .union 1440 1062), (23, .union 1440 1413),
  (118, .union 1539 147), (38, .union 1539 1328), (174, .union 1541 147), (123, .union 1542 147), (51, .union 1542 1315),
  (6, .union 1543 1317), (78, .union 1543 1318), (6, .union 1557 1317), (6, .union 1558 1317), (61, .union 1571 1317),
  (84, .union 1573 1336), (84, .union 1574 147), (92, .union 1584 147), (6, .union 1588 774), (101, .union 1592 147),
  (86, .union 1665 278), (24, .union 1665 1062), (110, .union 1666 147), (6, .union 1667 147), (111, .union 1668 147),
  (28, .union 1669 1328), (28, .union 1670 58), (28, .union 1680 1061), (18, .union 1680 1668), (110, .union 1696 147),
  (6, .union 1697 147), (6, .union 1698 147), (28, .union 1700 147), (147, .union 1793 147), (4, .union 1793 929),
  (23, .union 1793 1444), (23, .union 1794 550), (58, .union 1794 564), (44, .union 1794 568), (27, .union 1794 902),
  (23, .union 1794 1414), (84, .union 1795 147), (193, .union 1796 147), (106, .union 1797 147), (106, .union 1798 147),
  (49, .union 1808 59), (43, .union 1808 147), (19, .union 1808 277), (6, .union 1809 550), (6, .union 1810 147),
  (28, .union 1812 147), (174, .union 1824 147), (84, .union 1825 147), (84, .union 1826 147), (106, .union 1828 147),
  (3, .union 1840 774), (3, .union 1840 1084), (129, .union 1920 147), (14, .union 1921 316), (14, .union 1921 1084),
  (7, .union 1922 550), (21, .union 1922 1328), (51, .union 1924 147), (28, .union 1952 147), (147, .union 1984 147),
  (24, .union 1985 147), (24, .union 1986 147), (51, .union 1988 147), (24, .union 2016 549), (1100, .known 2047),
  (774, .known 2046), (774, .known 2045), (818, .known 2043), (1000, .known 2039), (1000, .known 1983),
  (89, .fixed 145 false), (89, .fixed 146 false), (104, .fixed 148 false), (139, .fixed 161 false), (139, .fixed 162 false),
  (153, .fixed 164 false), (139, .fixed 273 false), (139, .fixed 274 false), (153, .fixed 276 false), (189, .fixed 289 false),
  (189, .fixed 290 false), (203, .fixed 292 false), (143, .fixed 529 false), (143, .fixed 530 false), (157, .fixed 532 false),
  (192, .fixed 545 false), (192, .fixed 546 false), (207, .fixed 548 false), (140, .fixed 1041 false), (140, .fixed 1042 false),
  (154, .fixed 1044 false), (189, .fixed 1057 false), (189, .fixed 1058 false), (204, .fixed 1060 false), (153, .fixed 385 false),
  (153, .fixed 386 false), (168, .fixed 388 false), (157, .fixed 641 false), (157, .fixed 642 false), (172, .fixed 644 false),
  (207, .fixed 769 false), (207, .fixed 770 false), (221, .fixed 772 false), (154, .fixed 1153 false), (154, .fixed 1154 false),
  (169, .fixed 1156 false), (204, .fixed 1281 false), (204, .fixed 1282 false), (218, .fixed 1284 false), (208, .fixed 1537 false),
  (208, .fixed 1538 false), (222, .fixed 1540 false), (139, .fixed 131 false), (153, .fixed 133 false), (153, .fixed 134 false),
  (189, .fixed 259 false), (203, .fixed 261 false), (203, .fixed 262 false), (192, .fixed 515 false), (207, .fixed 517 false),
  (207, .fixed 518 false), (189, .fixed 1027 false), (204, .fixed 1029 false), (204, .fixed 1030 false), (104, .fixed 400 false),
  (153, .fixed 416 false), (107, .fixed 656 false), (157, .fixed 672 false), (157, .fixed 784 false), (207, .fixed 800 false),
  (105, .fixed 1168 false), (154, .fixed 1184 false), (154, .fixed 1296 false), (204, .fixed 1312 false), (158, .fixed 1552 false),
  (208, .fixed 1568 false), (125, .fixed 19 false), (139, .fixed 21 false), (139, .fixed 22 false), (174, .fixed 35 false),
  (189, .fixed 37 false), (189, .fixed 38 false), (172, .fixed 896 false), (169, .fixed 1408 false), (172, .fixed 1664 false),
  (222, .fixed 1792 false), (89, .fixed 176 false), (139, .fixed 304 false), (143, .fixed 560 false), (140, .fixed 1072 false),
  (125, .fixed 49 false), (125, .fixed 50 false), (139, .fixed 52 false), (189, .fixed 7 false), (200, .fixed 56 false),
  (22, .fixed 401 false), (22, .fixed 402 false), (41, .fixed 404 false), (86, .fixed 417 false), (86, .fixed 418 false),
  (105, .fixed 420 false), (27, .fixed 657 false), (27, .fixed 658 false), (46, .fixed 660 false), (91, .fixed 673 false),
  (91, .fixed 674 false), (109, .fixed 676 false), (91, .fixed 785 false), (91, .fixed 786 false), (109, .fixed 788 false),
  (155, .fixed 801 false), (155, .fixed 802 false), (173, .fixed 804 false), (23, .fixed 1169 false), (23, .fixed 1170 false),
  (42, .fixed 1172 false), (87, .fixed 1185 false), (87, .fixed 1186 false), (106, .fixed 1188 false), (87, .fixed 1297 false),
  (87, .fixed 1298 false), (106, .fixed 1300 false), (151, .fixed 1313 false), (151, .fixed 1314 false), (170, .fixed 1316 false),
  (92, .fixed 1553 false), (92, .fixed 1554 false), (110, .fixed 1556 false), (156, .fixed 1569 false), (156, .fixed 1570 false),
  (174, .fixed 1572 false), (6805, .fixed 147 true)]

def fiveTree35Node13 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix13 :=
  .leaf fiveTree35Combo13 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix13
    fiveTree35Combo13 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node13

end UnionClosedBoundary.FiniteMask
