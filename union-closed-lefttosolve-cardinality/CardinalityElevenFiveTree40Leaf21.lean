import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo21 : ShapeLPCombo 11 := [
  (143, .score 0), (49, .score 1), (163, .score 3), (163, .score 5), (163, .score 7),
  (166, .score 8), (76, .score 9), (76, .score 10), (1136, .union 51 15), (123, .union 131 61),
  (593, .union 140 49), (291, .union 143 50), (588, .union 176 141), (44, .union 177 13), (662, .union 177 15),
  (295, .union 179 13), (275, .union 259 44), (275, .union 259 184), (1263, .union 268 49), (501, .union 269 51),
  (1593, .union 270 178), (1084, .union 385 11), (1907, .union 385 14), (1308, .union 385 35), (714, .union 385 41),
  (1373, .union 385 42), (332, .union 385 43), (1443, .union 385 44), (775, .union 385 45), (1623, .union 385 46),
  (295, .union 385 47), (1718, .union 385 56), (775, .union 385 57), (1623, .union 385 58), (295, .union 385 59),
  (2065, .union 385 60), (713, .union 385 61), (1872, .union 385 62), (1393, .union 385 63), (329, .union 385 139),
  (184, .union 385 141), (98, .union 385 163), (575, .union 385 168), (12, .union 385 170), (597, .union 385 172),
  (77, .union 385 174), (69, .union 385 177), (322, .union 385 184), (77, .union 385 186), (618, .union 385 188),
  (244, .union 385 269), (555, .union 385 296), (127, .union 385 298), (570, .union 385 300), (923, .union 385 304),
  (1596, .union 385 306), (262, .union 385 307), (570, .union 385 312), (44, .union 385 314), (586, .union 385 316),
  (552, .union 392 385), (124, .union 394 385), (567, .union 396 385), (555, .union 416 385), (127, .union 418 385),
  (44, .union 434 385), (5, .union 515 178), (153, .union 515 305), (1114, .union 523 385), (2255, .union 524 385),
  (2404, .union 526 385), (1250, .union 527 385), (1117, .union 547 385), (1186, .union 552 385), (939, .union 554 385),
  (1382, .union 556 385), (1036, .union 558 385), (2251, .union 560 385), (77, .union 560 386), (2408, .union 562 385),
  (25, .union 563 305), (339, .union 563 385), (1382, .union 568 385), (1036, .union 570 385), (1577, .union 572 385),
  (1134, .union 574 385), (725, .union 641 50), (1047, .union 642 385), (334, .union 642 432), (735, .union 643 525),
  (520, .union 648 385), (88, .union 649 385), (936, .union 650 385), (383, .union 652 305), (367, .union 652 561),
  (420, .union 654 385), (431, .union 654 386), (853, .union 672 385), (939, .union 674 385), (152, .union 690 304),
  (666, .union 690 385), (182, .union 690 654), (161, .union 769 11), (529, .union 769 14), (245, .union 770 13),
  (1163, .union 776 385), (61, .union 777 385), (846, .union 778 385), (600, .union 782 642), (911, .union 800 385),
  (64, .union 801 385), (835, .union 802 385), (592, .union 818 515), (254, .union 896 140), (250, .union 896 176),
  (112, .union 898 816), (351, .union 898 818), (305, .union 1027 291), (577, .union 1027 385), (580, .union 1027 780),
  (1109, .union 1035 385), (784, .union 1036 386), (597, .union 1036 641), (903, .union 1037 385), (171, .union 1037 515),
  (446, .union 1037 898), (2404, .union 1038 385), (944, .union 1039 770), (1117, .union 1059 385), (1186, .union 1064 385),
  (91, .union 1065 385), (939, .union 1066 385), (1382, .union 1068 385), (1036, .union 1070 385), (318, .union 1072 769),
  (658, .union 1072 896), (469, .union 1072 899), (244, .union 1073 771), (2158, .union 1074 385), (218, .union 1074 643),
  (31, .union 1074 1039), (1254, .union 1075 385), (1382, .union 1080 385), (1036, .union 1082 385), (1577, .union 1084 385),
  (1134, .union 1086 385), (265, .union 1153 11), (77, .union 1153 14), (234, .union 1153 163), (70, .union 1153 524),
  (534, .union 1153 561), (64, .union 1153 778), (77, .union 1153 802), (53, .union 1154 268), (1243, .union 1154 816),
  (274, .union 1154 1039), (383, .union 1155 13), (731, .union 1155 50), (581, .union 1160 385), (88, .union 1161 385),
  (877, .union 1162 385), (58, .union 1162 386), (1200, .union 1164 515), (1013, .union 1166 385), (1186, .union 1184 385),
  (91, .union 1185 385), (939, .union 1186 385), (1382, .union 1200 385), (771, .union 1202 770), (61, .union 1202 897),
  (204, .union 1281 35), (769, .union 1281 50), (254, .union 1281 800), (5, .union 1281 1035), (36, .union 1281 1037),
  (150, .union 1282 13), (24, .union 1282 561), (532, .union 1282 563), (452, .union 1282 911), (560, .union 1282 1160),
  (179, .union 1282 1164), (302, .union 1283 267), (91, .union 1283 673), (205, .union 1283 911), (1163, .union 1288 385),
  (61, .union 1289 1283), (909, .union 1290 385), (1352, .union 1292 385), (293, .union 1294 769), (196, .union 1294 1027),
  (427, .union 1294 1283), (551, .union 1312 385), (64, .union 1313 1282), (835, .union 1314 385), (869, .union 1328 385),
  (411, .union 1328 1154), (42, .union 1328 1160), (32, .union 1328 1281), (161, .union 1330 643), (843, .union 1330 771),
  (628, .union 1408 652), (30, .union 1408 782), (254, .union 1408 1036), (250, .union 1408 1072), (61, .union 1409 818),
  (15, .union 1410 142), (615, .union 1410 176), (278, .union 1410 525), (622, .union 1537 304), (664, .union 1537 648),
  (33, .union 1537 782), (614, .union 1537 1312), (1761, .union 1538 385), (236, .union 1538 432), (595, .union 1538 1073),
  (1207, .union 1539 688), (691, .union 1539 1036), (1794, .union 1544 385), (873, .union 1545 385), (1721, .union 1546 385),
  (414, .union 1547 385), (2158, .union 1548 385), (956, .union 1549 385), (1992, .union 1550 385), (1260, .union 1551 385),
  (1796, .union 1568 385), (876, .union 1569 385), (1724, .union 1570 385), (418, .union 1571 385), (698, .union 1576 385),
  (742, .union 1580 385), (2166, .union 1584 385), (959, .union 1585 385), (1996, .union 1586 385), (998, .union 1587 385),
  (742, .union 1592 385), (786, .union 1596 385), (1249, .union 1664 385), (544, .union 1664 1073), (41, .union 1665 398),
  (416, .union 1665 525), (333, .union 1665 672), (83, .union 1665 1294), (187, .union 1666 305), (127, .union 1666 525),
  (634, .union 1666 561), (772, .union 1666 780), (337, .union 1667 782), (77, .union 1667 1314), (648, .union 1672 131),
  (46, .union 1672 259), (197, .union 1674 385), (738, .union 1676 131), (141, .union 1678 170), (698, .union 1696 259),
  (200, .union 1698 385), (439, .union 1712 385), (302, .union 1712 387), (738, .union 1792 13), (751, .union 1792 140),
  (24, .union 1792 178), (84, .union 1792 688), (176, .union 1792 1073), (379, .union 1793 268), (258, .union 1793 271),
  (204, .union 1793 1202), (5, .union 1793 1548), (1604, .union 1794 142), (90, .union 1794 688), (117, .union 1795 140),
  (264, .union 1795 176), (91, .union 1800 259), (577, .union 1800 385), (164, .union 1802 385), (705, .union 1804 385),
  (104, .union 1824 259), (567, .union 1824 385), (168, .union 1826 385), (249, .union 1840 385), (460, .union 1840 1027),
  (36, .union 1920 690), (632, .union 1920 1072), (358, .union 1921 563), (20, .union 1921 1166), (164, .union 1922 51),
  (705, .union 1984 385), (103, .union 1986 385), (11000, .known 2047), (6988, .known 2046), (8967, .known 2045),
  (10000, .known 2043), (10000, .known 2031), (10000, .known 1983), (711, .fixed 137 false), (1371, .fixed 138 false),
  (714, .fixed 161 false), (1373, .fixed 162 false), (691, .fixed 265 false), (1350, .fixed 266 false), (693, .fixed 289 false),
  (1353, .fixed 290 false), (1322, .fixed 521 false), (1981, .fixed 522 false), (1324, .fixed 545 false), (1984, .fixed 546 false),
  (1322, .fixed 1033 false), (1981, .fixed 1034 false), (1324, .fixed 1057 false), (1984, .fixed 1058 false), (126448, .fixed 385 true)]

def fiveTree40Node21 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix21 :=
  .leaf fiveTree40Combo21 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix21
    fiveTree40Combo21 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node21

end UnionClosedBoundary.FiniteMask
