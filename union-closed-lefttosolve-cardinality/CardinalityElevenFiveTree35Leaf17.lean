import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo17 : ShapeLPCombo 11 := [
  (15, .score 0), (7, .score 1), (7, .score 2), (17, .score 4), (23, .score 5),
  (8, .score 7), (8, .score 8), (7, .score 9), (8, .score 10), (160, .union 49 7),
  (55, .union 50 49), (55, .union 52 49), (64, .union 56 23), (80, .union 58 49), (2, .union 59 7),
  (2, .union 60 7), (78, .union 60 49), (5, .union 62 49), (159, .union 135 49), (76, .union 147 49),
  (76, .union 149 49), (113, .union 150 49), (18, .union 150 52), (13, .union 150 54), (23, .union 163 49),
  (23, .union 165 49), (13, .union 166 7), (30, .union 166 49), (8, .union 178 49), (8, .union 180 49),
  (76, .union 184 49), (158, .union 263 49), (77, .union 275 49), (77, .union 277 49), (52, .union 278 49),
  (18, .union 278 50), (24, .union 291 49), (24, .union 293 49), (92, .union 294 49), (9, .union 306 49),
  (9, .union 308 49), (76, .union 312 49), (155, .union 387 49), (80, .union 389 49), (223, .union 390 49),
  (96, .union 391 49), (73, .union 401 49), (65, .union 402 49), (140, .union 404 49), (19, .union 417 49),
  (87, .union 418 49), (87, .union 420 49), (13, .union 422 7), (5, .union 432 49), (108, .union 519 49),
  (81, .union 531 49), (81, .union 533 49), (149, .union 534 49), (2, .union 535 263), (67, .union 547 49),
  (67, .union 549 49), (40, .union 550 49), (56, .union 550 519), (13, .union 562 49), (13, .union 564 49),
  (78, .union 568 49), (5, .union 572 389), (159, .union 643 49), (159, .union 645 49), (227, .union 646 49),
  (101, .union 647 49), (76, .union 657 49), (52, .union 658 49), (46, .union 658 56), (100, .union 660 49),
  (64, .union 662 49), (23, .union 673 49), (91, .union 674 49), (44, .union 676 49), (17, .union 678 23),
  (1, .union 678 279), (8, .union 688 49), (65, .union 771 49), (47, .union 771 676), (136, .union 773 49),
  (227, .union 774 49), (102, .union 775 49), (77, .union 785 49), (145, .union 786 49), (145, .union 788 49),
  (84, .union 790 49), (79, .union 801 49), (92, .union 802 49), (20, .union 804 49), (46, .union 804 658),
  (19, .union 806 49), (9, .union 816 49), (155, .union 897 49), (223, .union 898 49), (96, .union 899 49),
  (223, .union 900 49), (96, .union 901 49), (179, .union 902 49), (65, .union 912 49), (78, .union 914 49),
  (78, .union 916 49), (87, .union 928 49), (13, .union 930 49), (1, .union 932 789), (163, .union 1031 49),
  (80, .union 1043 49), (80, .union 1045 49), (83, .union 1046 49), (18, .union 1046 912), (5, .union 1047 903),
  (27, .union 1059 49), (27, .union 1061 49), (51, .union 1062 49), (43, .union 1062 1046), (12, .union 1074 49),
  (12, .union 1076 49), (79, .union 1080 49), (4, .union 1082 1046), (4, .union 1084 535), (70, .union 1155 49),
  (12, .union 1155 57), (18, .union 1155 773), (58, .union 1155 912), (28, .union 1157 39), (74, .union 1157 49),
  (226, .union 1158 49), (100, .union 1159 49), (76, .union 1169 49), (143, .union 1170 49), (139, .union 1172 49),
  (82, .union 1174 49), (22, .union 1185 49), (90, .union 1186 49), (90, .union 1188 49), (8, .union 1200 49),
  (112, .union 1283 49), (47, .union 1283 166), (67, .union 1285 49), (68, .union 1285 402), (227, .union 1286 49),
  (101, .union 1287 49), (76, .union 1297 49), (100, .union 1298 49), (44, .union 1298 660), (144, .union 1300 49),
  (83, .union 1302 49), (23, .union 1313 49), (91, .union 1314 49), (91, .union 1316 49), (18, .union 1318 49),
  (8, .union 1328 49), (154, .union 1409 49), (222, .union 1410 49), (95, .union 1411 49), (222, .union 1412 49),
  (95, .union 1413 49), (178, .union 1414 49), (7, .union 1415 662), (68, .union 1424 49), (16, .union 1424 56),
  (77, .union 1426 49), (77, .union 1428 49), (86, .union 1440 49), (12, .union 1442 787), (163, .union 1539 49),
  (55, .union 1541 49), (7, .union 1541 402), (45, .union 1541 1157), (56, .union 1541 1424), (230, .union 1542 49),
  (105, .union 1543 49), (80, .union 1553 49), (125, .union 1554 49), (23, .union 1554 1285), (5, .union 1555 570),
  (148, .union 1556 49), (87, .union 1558 49), (27, .union 1569 49), (10, .union 1570 49), (71, .union 1570 389),
  (2, .union 1570 568), (12, .union 1570 1444), (95, .union 1572 49), (22, .union 1574 49), (12, .union 1584 49),
  (4, .union 1592 406), (157, .union 1665 49), (226, .union 1666 49), (100, .union 1667 49), (226, .union 1668 49),
  (145, .union 1669 49), (183, .union 1670 49), (12, .union 1671 662), (56, .union 1680 49), (75, .union 1680 278),
  (12, .union 1680 1157), (1, .union 1680 1665), (82, .union 1682 49), (82, .union 1684 49), (90, .union 1696 49),
  (17, .union 1698 49), (17, .union 1700 49), (67, .union 1793 49), (75, .union 1793 406), (17, .union 1793 1190),
  (227, .union 1794 49), (101, .union 1795 49), (227, .union 1796 49), (101, .union 1797 49), (184, .union 1798 49),
  (13, .union 1799 49), (144, .union 1808 49), (83, .union 1810 49), (83, .union 1812 49), (91, .union 1824 49),
  (18, .union 1826 49), (18, .union 1828 49), (222, .union 1920 49), (95, .union 1921 49), (178, .union 1922 49),
  (178, .union 1924 49), (7, .union 1925 787), (105, .union 1926 787), (77, .union 1936 49), (12, .union 1952 49),
  (260, .union 1984 49), (104, .union 1985 49), (202, .union 1986 49), (202, .union 1988 49), (48, .union 2000 771),
  (26, .union 2000 804), (4, .union 2000 1172), (5, .union 2000 1557), (5, .union 2016 773), (1, .union 2016 1046),
  (1100, .known 2047), (685, .known 2046), (843, .known 2045), (843, .known 2043), (1000, .known 2039),
  (1000, .known 1983), (123, .fixed 145 false), (175, .fixed 146 false), (175, .fixed 148 false), (81, .fixed 161 false),
  (134, .fixed 162 false), (134, .fixed 164 false), (123, .fixed 273 false), (176, .fixed 274 false), (176, .fixed 276 false),
  (82, .fixed 289 false), (135, .fixed 290 false), (135, .fixed 292 false), (126, .fixed 529 false), (179, .fixed 530 false),
  (179, .fixed 532 false), (85, .fixed 545 false), (138, .fixed 546 false), (138, .fixed 548 false), (126, .fixed 1041 false),
  (178, .fixed 1042 false), (178, .fixed 1044 false), (84, .fixed 1057 false), (137, .fixed 1058 false), (137, .fixed 1060 false),
  (184, .fixed 385 false), (237, .fixed 386 false), (237, .fixed 388 false), (187, .fixed 641 false), (240, .fixed 642 false),
  (240, .fixed 644 false), (188, .fixed 769 false), (240, .fixed 770 false), (240, .fixed 772 false), (186, .fixed 1153 false),
  (239, .fixed 1154 false), (239, .fixed 1156 false), (187, .fixed 1281 false), (240, .fixed 1282 false), (240, .fixed 1284 false),
  (190, .fixed 1537 false), (243, .fixed 1538 false), (243, .fixed 1540 false), (187, .fixed 131 false), (187, .fixed 133 false),
  (240, .fixed 134 false), (188, .fixed 259 false), (188, .fixed 261 false), (240, .fixed 262 false), (190, .fixed 515 false),
  (190, .fixed 517 false), (243, .fixed 518 false), (190, .fixed 1027 false), (190, .fixed 1029 false), (243, .fixed 1030 false),
  (173, .fixed 400 false), (131, .fixed 416 false), (175, .fixed 656 false), (134, .fixed 672 false), (176, .fixed 784 false),
  (135, .fixed 800 false), (175, .fixed 1168 false), (134, .fixed 1184 false), (175, .fixed 1296 false), (134, .fixed 1312 false),
  (178, .fixed 1552 false), (137, .fixed 1568 false), (126, .fixed 19 false), (126, .fixed 21 false), (179, .fixed 22 false),
  (85, .fixed 35 false), (85, .fixed 37 false), (138, .fixed 38 false), (237, .fixed 896 false), (236, .fixed 1408 false),
  (239, .fixed 1664 false), (240, .fixed 1792 false), (70, .fixed 176 false), (70, .fixed 304 false), (73, .fixed 560 false),
  (73, .fixed 1072 false), (16505, .fixed 49 true)]

def fiveTree35Node17 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix17 :=
  .leaf fiveTree35Combo17 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix17
    fiveTree35Combo17 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node17

end UnionClosedBoundary.FiniteMask
