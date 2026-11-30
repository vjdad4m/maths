import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo19 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (12, .score 4), (12, .score 5),
  (16, .score 7), (16, .score 8), (16, .score 9), (7, .score 10), (58, .union 56 7),
  (94, .union 176 7), (26, .union 184 7), (90, .union 184 135), (80, .union 263 177), (26, .union 263 178),
  (31, .union 263 180), (25, .union 312 135), (21, .union 314 135), (85, .union 387 312), (85, .union 389 186),
  (13, .union 391 312), (85, .union 568 390), (61, .union 643 316), (2, .union 643 432), (21, .union 643 569),
  (37, .union 645 149), (48, .union 645 562), (26, .union 646 316), (37, .union 646 534), (21, .union 646 572),
  (13, .union 647 568), (21, .union 771 185), (44, .union 773 547), (38, .union 773 549), (37, .union 774 278),
  (200, .union 896 23), (199, .union 896 39), (185, .union 896 49), (185, .union 896 50), (158, .union 896 51),
  (158, .union 896 52), (158, .union 896 53), (158, .union 896 54), (103, .union 896 55), (178, .union 896 56),
  (223, .union 896 57), (223, .union 896 58), (182, .union 896 59), (223, .union 896 60), (182, .union 896 61),
  (182, .union 896 62), (170, .union 896 63), (122, .union 896 147), (85, .union 896 149), (88, .union 896 150),
  (59, .union 896 151), (121, .union 896 163), (121, .union 896 165), (103, .union 896 166), (57, .union 896 167),
  (54, .union 896 178), (87, .union 896 188), (24, .union 896 263), (15, .union 896 275), (52, .union 896 277),
  (85, .union 896 278), (59, .union 896 279), (76, .union 896 291), (56, .union 896 293), (36, .union 896 294),
  (57, .union 896 295), (124, .union 896 304), (54, .union 896 305), (80, .union 896 306), (80, .union 896 308),
  (87, .union 896 313), (66, .union 896 314), (44, .union 896 401), (44, .union 896 402), (44, .union 896 404),
  (43, .union 896 417), (43, .union 896 418), (43, .union 896 420), (163, .union 896 519), (122, .union 896 531),
  (122, .union 896 533), (85, .union 896 534), (59, .union 896 535), (63, .union 896 547), (83, .union 896 549),
  (121, .union 896 550), (57, .union 896 551), (59, .union 896 560), (80, .union 896 561), (80, .union 896 564),
  (48, .union 896 568), (66, .union 896 569), (87, .union 896 570), (66, .union 896 572), (44, .union 896 657),
  (44, .union 896 660), (43, .union 896 676), (13, .union 896 775), (44, .union 896 785), (81, .union 896 786),
  (44, .union 896 788), (43, .union 896 801), (43, .union 896 802), (43, .union 896 804), (7, .union 897 673),
  (7, .union 898 658), (2, .union 1031 673), (238, .union 1031 896), (200, .union 1043 896), (200, .union 1045 896),
  (200, .union 1046 896), (154, .union 1047 896), (199, .union 1059 896), (199, .union 1061 896), (199, .union 1062 896),
  (153, .union 1063 896), (185, .union 1072 896), (158, .union 1073 896), (158, .union 1074 896), (103, .union 1075 896),
  (158, .union 1076 896), (103, .union 1077 896), (103, .union 1078 896), (207, .union 1080 896), (182, .union 1081 896),
  (182, .union 1082 896), (113, .union 1083 896), (182, .union 1084 896), (113, .union 1085 896), (113, .union 1086 896),
  (34, .union 1155 293), (2, .union 1155 688), (38, .union 1155 896), (37, .union 1157 658), (43, .union 1157 674),
  (43, .union 1157 896), (163, .union 1158 896), (66, .union 1159 185), (20, .union 1159 293), (13, .union 1159 547),
  (9, .union 1159 673), (59, .union 1171 896), (59, .union 1173 896), (59, .union 1174 896), (121, .union 1185 896),
  (18, .union 1186 896), (57, .union 1187 896), (121, .union 1188 896), (57, .union 1189 896), (57, .union 1190 896),
  (87, .union 1208 896), (18, .union 1283 166), (23, .union 1283 275), (45, .union 1283 291), (2, .union 1285 816),
  (58, .union 1285 1170), (103, .union 1285 1186), (22, .union 1286 673), (24, .union 1286 896), (87, .union 1286 1155),
  (29, .union 1286 1169), (108, .union 1287 896), (122, .union 1297 896), (122, .union 1298 896), (82, .union 1299 896),
  (122, .union 1300 896), (59, .union 1301 896), (59, .union 1302 896), (73, .union 1313 896), (121, .union 1314 896),
  (102, .union 1315 896), (121, .union 1316 896), (57, .union 1317 896), (57, .union 1318 896), (80, .union 1328 896),
  (81, .union 1336 896), (34, .union 1408 150), (84, .union 1408 275), (10, .union 1408 293), (85, .union 1409 294),
  (57, .union 1410 277), (13, .union 1411 277), (85, .union 1412 896), (13, .union 1413 1200), (13, .union 1414 1170),
  (44, .union 1424 896), (43, .union 1440 896), (162, .union 1539 896), (1, .union 1539 1200), (157, .union 1541 896),
  (6, .union 1541 1336), (16, .union 1542 1080), (26, .union 1542 1169), (48, .union 1542 1313), (2, .union 1543 773),
  (106, .union 1543 1172), (122, .union 1553 896), (122, .union 1554 896), (59, .union 1555 896), (122, .union 1556 896),
  (59, .union 1557 896), (59, .union 1558 896), (48, .union 1569 774), (66, .union 1569 896), (7, .union 1569 900),
  (121, .union 1570 896), (57, .union 1571 896), (63, .union 1572 771), (18, .union 1572 896), (27, .union 1572 1410),
  (57, .union 1573 896), (57, .union 1574 896), (26, .union 1584 135), (54, .union 1584 896), (8, .union 1585 896),
  (8, .union 1586 896), (8, .union 1588 896), (39, .union 1592 1157), (48, .union 1592 1283), (2, .union 1664 186),
  (26, .union 1664 305), (32, .union 1664 562), (66, .union 1664 1200), (73, .union 1665 1542), (12, .union 1665 1572),
  (2, .union 1666 180), (82, .union 1666 896), (13, .union 1667 1172), (15, .union 1668 7), (70, .union 1668 896),
  (13, .union 1669 560), (13, .union 1670 176), (44, .union 1680 896), (43, .union 1696 896), (57, .union 1792 7),
  (26, .union 1792 52), (23, .union 1792 312), (8, .union 1792 896), (13, .union 1792 1170), (82, .union 1793 896),
  (2, .union 1793 1170), (29, .union 1794 184), (52, .union 1794 560), (3, .union 1794 1172), (13, .union 1795 1169),
  (17, .union 1796 176), (3, .union 1796 673), (36, .union 1796 1170), (28, .union 1796 1283), (13, .union 1797 1169),
  (13, .union 1798 896), (44, .union 1808 896), (43, .union 1824 896), (15, .union 1920 1169), (46, .union 1924 180),
  (26, .union 1924 1169), (1100, .known 2047), (849, .known 2046), (849, .known 2045), (849, .known 2043),
  (1000, .known 2039), (1000, .known 1983), (156, .fixed 145 false), (156, .fixed 146 false), (156, .fixed 148 false),
  (156, .fixed 161 false), (156, .fixed 162 false), (156, .fixed 164 false), (156, .fixed 273 false), (156, .fixed 274 false),
  (156, .fixed 276 false), (156, .fixed 289 false), (156, .fixed 290 false), (156, .fixed 292 false), (156, .fixed 529 false),
  (156, .fixed 530 false), (156, .fixed 532 false), (156, .fixed 545 false), (156, .fixed 546 false), (156, .fixed 548 false),
  (217, .fixed 1041 false), (217, .fixed 1042 false), (217, .fixed 1044 false), (216, .fixed 1057 false), (216, .fixed 1058 false),
  (216, .fixed 1060 false), (127, .fixed 385 false), (127, .fixed 386 false), (127, .fixed 388 false), (127, .fixed 641 false),
  (127, .fixed 642 false), (127, .fixed 644 false), (127, .fixed 769 false), (127, .fixed 770 false), (127, .fixed 772 false),
  (188, .fixed 1153 false), (188, .fixed 1154 false), (188, .fixed 1156 false), (188, .fixed 1281 false), (188, .fixed 1282 false),
  (188, .fixed 1284 false), (188, .fixed 1537 false), (188, .fixed 1538 false), (188, .fixed 1540 false), (188, .fixed 131 false),
  (188, .fixed 133 false), (188, .fixed 134 false), (188, .fixed 259 false), (188, .fixed 261 false), (188, .fixed 262 false),
  (188, .fixed 515 false), (188, .fixed 517 false), (188, .fixed 518 false), (249, .fixed 1027 false), (249, .fixed 1029 false),
  (249, .fixed 1030 false), (96, .fixed 400 false), (95, .fixed 416 false), (96, .fixed 656 false), (95, .fixed 672 false),
  (96, .fixed 784 false), (95, .fixed 800 false), (156, .fixed 1168 false), (156, .fixed 1184 false), (156, .fixed 1296 false),
  (156, .fixed 1312 false), (156, .fixed 1552 false), (156, .fixed 1568 false), (217, .fixed 19 false), (217, .fixed 21 false),
  (217, .fixed 22 false), (216, .fixed 35 false), (216, .fixed 37 false), (216, .fixed 38 false), (14957, .fixed 896 true)]

def fiveTree35Node19 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix19 :=
  .leaf fiveTree35Combo19 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix19
    fiveTree35Combo19 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node19

end UnionClosedBoundary.FiniteMask
