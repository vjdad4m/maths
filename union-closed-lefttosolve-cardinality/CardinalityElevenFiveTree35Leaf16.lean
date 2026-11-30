import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo16 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (13, .score 4), (12, .score 5),
  (8, .score 7), (8, .score 8), (7, .score 9), (7, .score 10), (158, .union 53 7),
  (9, .union 54 7), (190, .union 56 7), (16, .union 58 7), (42, .union 147 7), (42, .union 149 7),
  (42, .union 150 7), (52, .union 163 7), (52, .union 165 7), (12, .union 166 7), (2, .union 166 56),
  (74, .union 177 7), (74, .union 178 7), (161, .union 180 7), (210, .union 184 7), (5, .union 185 7),
  (69, .union 186 7), (79, .union 188 7), (9, .union 263 51), (10, .union 263 186), (42, .union 275 7),
  (42, .union 277 7), (42, .union 278 7), (52, .union 291 7), (52, .union 293 7), (12, .union 294 7),
  (74, .union 305 7), (74, .union 306 7), (74, .union 308 7), (210, .union 312 7), (3, .union 313 7),
  (20, .union 313 135), (79, .union 314 7), (71, .union 316 7), (74, .union 387 7), (57, .union 389 313),
  (107, .union 401 7), (65, .union 402 7), (90, .union 404 7), (117, .union 417 7), (75, .union 418 7),
  (56, .union 420 7), (139, .union 432 7), (159, .union 440 7), (8, .union 519 316), (18, .union 519 404),
  (48, .union 531 7), (48, .union 533 7), (22, .union 534 7), (27, .union 534 390), (58, .union 547 7),
  (49, .union 550 7), (9, .union 550 387), (80, .union 561 7), (80, .union 562 7), (80, .union 564 7),
  (217, .union 568 7), (87, .union 569 7), (50, .union 572 7), (37, .union 572 390), (15, .union 643 570),
  (72, .union 645 570), (29, .union 646 185), (41, .union 646 418), (113, .union 657 7), (113, .union 658 7),
  (26, .union 660 7), (123, .union 673 7), (116, .union 674 7), (145, .union 688 7), (167, .union 696 7),
  (113, .union 785 7), (69, .union 786 7), (70, .union 788 7), (39, .union 788 786), (123, .union 801 7),
  (28, .union 802 771), (116, .union 804 7), (145, .union 816 7), (167, .union 824 7), (42, .union 897 402),
  (4, .union 897 788), (95, .union 897 802), (35, .union 898 7), (16, .union 898 676), (13, .union 899 660),
  (156, .union 900 7), (6, .union 902 786), (7, .union 902 804), (178, .union 912 7), (40, .union 916 7),
  (188, .union 928 7), (52, .union 929 7), (52, .union 930 7), (52, .union 932 7), (48, .union 1043 7),
  (48, .union 1045 7), (22, .union 1046 7), (27, .union 1046 774), (58, .union 1059 7), (48, .union 1061 7),
  (10, .union 1061 897), (1, .union 1062 7), (57, .union 1062 774), (80, .union 1073 7), (80, .union 1074 7),
  (80, .union 1076 7), (215, .union 1080 7), (1, .union 1080 387), (51, .union 1081 7), (87, .union 1084 7),
  (58, .union 1155 1082), (64, .union 1157 676), (4, .union 1157 897), (3, .union 1158 166), (88, .union 1158 898),
  (25, .union 1169 7), (113, .union 1170 7), (113, .union 1172 7), (123, .union 1185 7), (116, .union 1186 7),
  (145, .union 1200 7), (167, .union 1208 7), (7, .union 1285 674), (42, .union 1285 676), (13, .union 1285 901),
  (28, .union 1286 294), (113, .union 1297 7), (25, .union 1298 7), (63, .union 1298 771), (25, .union 1298 773),
  (113, .union 1300 7), (123, .union 1314 7), (116, .union 1316 7), (145, .union 1328 7), (167, .union 1336 7),
  (35, .union 1409 7), (45, .union 1409 185), (58, .union 1409 549), (156, .union 1412 7), (13, .union 1414 1313),
  (178, .union 1424 7), (40, .union 1425 7), (40, .union 1426 7), (40, .union 1428 7), (188, .union 1440 7),
  (52, .union 1442 7), (29, .union 1539 1082), (68, .union 1539 1313), (26, .union 1541 1031), (71, .union 1541 1188),
  (18, .union 1542 166), (78, .union 1542 1169), (1, .union 1542 1444), (4, .union 1553 7), (116, .union 1553 1410),
  (120, .union 1554 7), (120, .union 1556 7), (78, .union 1569 7), (51, .union 1569 1444), (71, .union 1570 7),
  (18, .union 1570 1285), (40, .union 1570 1410), (81, .union 1572 7), (28, .union 1572 389), (21, .union 1572 390),
  (152, .union 1584 7), (8, .union 1585 774), (8, .union 1586 1283), (8, .union 1588 1283), (174, .union 1592 7),
  (17, .union 1665 166), (13, .union 1665 294), (61, .union 1665 420), (10, .union 1665 1285), (42, .union 1665 1313),
  (7, .union 1665 1316), (13, .union 1665 1413), (125, .union 1666 57), (10, .union 1666 1169), (1, .union 1666 1186),
  (26, .union 1666 1188), (21, .union 1667 60), (161, .union 1668 7), (1, .union 1668 658), (21, .union 1669 7),
  (21, .union 1670 57), (185, .union 1680 7), (48, .union 1681 7), (48, .union 1682 7), (48, .union 1684 7),
  (194, .union 1696 7), (60, .union 1697 7), (61, .union 1698 7), (60, .union 1700 7), (87, .union 1712 7),
  (55, .union 1793 643), (54, .union 1793 660), (23, .union 1793 1157), (4, .union 1793 1186), (25, .union 1793 1188),
  (128, .union 1794 7), (32, .union 1794 1155), (2, .union 1794 1186), (21, .union 1795 60), (33, .union 1796 7),
  (129, .union 1796 58), (21, .union 1797 7), (21, .union 1798 60), (185, .union 1808 7), (48, .union 1809 7),
  (48, .union 1810 7), (48, .union 1812 7), (194, .union 1824 7), (60, .union 1825 7), (60, .union 1826 7),
  (60, .union 1828 7), (87, .union 1840 7), (13, .union 1848 660), (63, .union 1848 1286), (18, .union 1848 1409),
  (227, .union 1920 7), (9, .union 1921 7), (84, .union 1921 60), (7, .union 1921 660), (100, .union 1922 7),
  (39, .union 1924 56), (25, .union 1924 773), (36, .union 1924 1081), (128, .union 1936 7), (139, .union 1952 7),
  (96, .union 1984 7), (21, .union 1984 643), (21, .union 1984 646), (41, .union 1984 773), (76, .union 1984 1283),
  (13, .union 1984 1411), (91, .union 1985 7), (18, .union 1985 645), (109, .union 1986 7), (92, .union 1988 7),
  (17, .union 1988 898), (142, .union 2000 7), (155, .union 2016 7), (1100, .known 2047), (682, .known 2046),
  (682, .known 2045), (682, .known 2043), (1000, .known 2039), (1000, .known 1983), (150, .fixed 145 false),
  (150, .fixed 146 false), (150, .fixed 148 false), (157, .fixed 161 false), (157, .fixed 162 false), (157, .fixed 164 false),
  (150, .fixed 273 false), (150, .fixed 274 false), (150, .fixed 276 false), (157, .fixed 289 false), (157, .fixed 290 false),
  (157, .fixed 292 false), (155, .fixed 529 false), (155, .fixed 530 false), (155, .fixed 532 false), (162, .fixed 545 false),
  (162, .fixed 546 false), (162, .fixed 548 false), (155, .fixed 1041 false), (155, .fixed 1042 false), (155, .fixed 1044 false),
  (162, .fixed 1057 false), (162, .fixed 1058 false), (162, .fixed 1060 false), (183, .fixed 385 false), (183, .fixed 386 false),
  (183, .fixed 388 false), (188, .fixed 641 false), (188, .fixed 642 false), (188, .fixed 644 false), (188, .fixed 769 false),
  (188, .fixed 770 false), (188, .fixed 772 false), (188, .fixed 1153 false), (188, .fixed 1154 false), (188, .fixed 1156 false),
  (188, .fixed 1281 false), (188, .fixed 1282 false), (188, .fixed 1284 false), (193, .fixed 1537 false), (193, .fixed 1538 false),
  (193, .fixed 1540 false), (132, .fixed 131 false), (132, .fixed 133 false), (132, .fixed 134 false), (132, .fixed 259 false),
  (132, .fixed 261 false), (132, .fixed 262 false), (137, .fixed 515 false), (137, .fixed 517 false), (137, .fixed 518 false),
  (137, .fixed 1027 false), (137, .fixed 1029 false), (137, .fixed 1030 false), (201, .fixed 400 false), (208, .fixed 416 false),
  (205, .fixed 656 false), (213, .fixed 672 false), (205, .fixed 784 false), (213, .fixed 800 false), (205, .fixed 1168 false),
  (213, .fixed 1184 false), (205, .fixed 1296 false), (213, .fixed 1312 false), (210, .fixed 1552 false), (218, .fixed 1568 false),
  (99, .fixed 19 false), (99, .fixed 21 false), (99, .fixed 22 false), (107, .fixed 35 false), (107, .fixed 37 false),
  (107, .fixed 38 false), (238, .fixed 896 false), (238, .fixed 1408 false), (243, .fixed 1664 false), (243, .fixed 1792 false),
  (175, .fixed 176 false), (175, .fixed 304 false), (180, .fixed 560 false), (180, .fixed 1072 false), (124, .fixed 49 false),
  (124, .fixed 50 false), (124, .fixed 52 false), (13282, .fixed 7 true)]

def fiveTree35Node16 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix16 :=
  .leaf fiveTree35Combo16 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix16
    fiveTree35Combo16 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node16

end UnionClosedBoundary.FiniteMask
