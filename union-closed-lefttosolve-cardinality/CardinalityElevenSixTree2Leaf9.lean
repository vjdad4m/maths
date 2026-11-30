import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree2Combo9 : ShapeLPCombo 11 := [
  (167, .score 0), (162, .score 1), (162, .score 2), (69, .score 3), (63, .score 4),
  (69, .score 5), (115, .score 8), (84, .score 9), (109, .score 10), (111, .union 25 7),
  (850, .union 27 7), (209, .union 29 7), (766, .union 41 7), (467, .union 42 7), (1508, .union 50 7),
  (1885, .union 56 7), (267, .union 60 7), (386, .union 267 7), (386, .union 269 7), (648, .union 270 7),
  (436, .union 275 7), (436, .union 277 7), (486, .union 278 7), (217, .union 281 7), (335, .union 281 26),
  (722, .union 281 60), (1050, .union 282 7), (273, .union 282 28), (1323, .union 284 7), (386, .union 291 7),
  (386, .union 293 7), (436, .union 294 7), (1223, .union 297 7), (1273, .union 298 7), (166, .union 300 7),
  (113, .union 305 28), (163, .union 305 43), (1266, .union 306 7), (57, .union 306 28), (1323, .union 308 7),
  (2160, .union 312 7), (689, .union 313 7), (669, .union 314 7), (81, .union 314 44), (578, .union 316 7),
  (172, .union 316 61), (660, .union 523 7), (244, .union 525 7), (180, .union 526 7), (710, .union 531 7),
  (760, .union 534 7), (1408, .union 537 7), (787, .union 538 7), (363, .union 538 49), (822, .union 540 41),
  (206, .union 540 42), (425, .union 547 7), (660, .union 549 7), (204, .union 550 62), (720, .union 553 7),
  (524, .union 553 19), (61, .union 553 35), (1547, .union 554 7), (244, .union 556 54), (996, .union 556 305),
  (61, .union 556 553), (163, .union 561 28), (1107, .union 561 300), (856, .union 562 7), (97, .union 562 57),
  (1338, .union 564 7), (164, .union 564 26), (96, .union 564 42), (2434, .union 568 7), (121, .union 569 7),
  (1085, .union 570 7), (1435, .union 769 7), (567, .union 770 11), (506, .union 770 19), (376, .union 770 22),
  (24, .union 770 53), (245, .union 771 562), (567, .union 772 13), (2, .union 772 533), (506, .union 772 550),
  (398, .union 772 562), (245, .union 773 556), (156, .union 774 7), (139, .union 774 537), (1449, .union 776 7),
  (302, .union 776 37), (374, .union 776 57), (1083, .union 777 7), (333, .union 778 7), (800, .union 778 52),
  (301, .union 780 56), (204, .union 780 533), (497, .union 780 540), (131, .union 780 553), (1660, .union 784 7),
  (504, .union 784 533), (1133, .union 785 7), (278, .union 786 41), (905, .union 786 57), (470, .union 788 13),
  (207, .union 788 52), (443, .union 788 526), (63, .union 788 538), (2020, .union 792 7), (517, .union 793 7),
  (578, .union 794 7), (1075, .union 796 7), (2125, .union 800 7), (178, .union 801 13), (338, .union 801 28),
  (567, .union 801 37), (740, .union 802 7), (393, .union 802 21), (13, .union 804 23), (800, .union 804 45),
  (320, .union 804 47), (1970, .union 808 7), (456, .union 809 7), (517, .union 812 7), (2020, .union 816 7),
  (517, .union 817 7), (578, .union 818 7), (785, .union 820 7), (1602, .union 824 7), (436, .union 1035 7),
  (436, .union 1037 7), (486, .union 1038 7), (274, .union 1043 7), (212, .union 1043 561), (486, .union 1045 7),
  (536, .union 1046 7), (187, .union 1049 7), (1136, .union 1049 42), (1100, .union 1050 7), (273, .union 1050 25),
  (1230, .union 1052 7), (143, .union 1052 26), (436, .union 1059 7), (436, .union 1061 7), (486, .union 1062 7),
  (653, .union 1065 7), (335, .union 1065 35), (285, .union 1065 52), (896, .union 1066 7), (273, .union 1066 46),
  (154, .union 1066 54), (1041, .union 1068 7), (283, .union 1068 58), (273, .union 1073 35), (273, .union 1073 37),
  (172, .union 1073 59), (61, .union 1073 542), (544, .union 1073 572), (1373, .union 1074 7), (1144, .union 1076 7),
  (229, .union 1076 30), (1641, .union 1080 7), (570, .union 1080 30), (750, .union 1081 7), (811, .union 1082 7),
  (811, .union 1084 7), (1261, .union 1281 26), (471, .union 1282 7), (49, .union 1282 11), (780, .union 1282 14),
  (22, .union 1283 7), (1300, .union 1284 7), (22, .union 1285 56), (72, .union 1286 7), (1951, .union 1288 7),
  (859, .union 1289 7), (598, .union 1290 11), (311, .union 1290 57), (378, .union 1292 7), (531, .union 1292 58),
  (1990, .union 1296 7), (909, .union 1297 7), (217, .union 1298 7), (208, .union 1298 25), (534, .union 1298 51),
  (625, .union 1300 44), (335, .union 1300 46), (1796, .union 1304 7), (305, .union 1306 7), (305, .union 1308 7),
  (1370, .union 1312 7), (474, .union 1312 14), (107, .union 1312 58), (367, .union 1313 52), (492, .union 1313 54),
  (909, .union 1314 7), (909, .union 1316 7), (1746, .union 1320 7), (1796, .union 1328 7), (1328, .union 1336 7),
  (1474, .union 1537 7), (56, .union 1538 7), (362, .union 1538 28), (748, .union 1538 49), (185, .union 1538 52),
  (161, .union 1538 63), (296, .union 1539 60), (42, .union 1540 26), (637, .union 1540 43), (793, .union 1540 49),
  (41, .union 1540 56), (296, .union 1541 44), (346, .union 1542 56), (2164, .union 1544 7), (826, .union 1545 53),
  (307, .union 1545 55), (638, .union 1546 28), (545, .union 1546 35), (629, .union 1548 7), (310, .union 1548 22),
  (100, .union 1548 52), (144, .union 1548 55), (319, .union 1552 31), (1254, .union 1552 38), (86, .union 1552 526),
  (235, .union 1552 547), (65, .union 1552 561), (244, .union 1552 1329), (415, .union 1553 525), (254, .union 1553 535),
  (61, .union 1553 566), (452, .union 1553 572), (1233, .union 1554 7), (1233, .union 1556 7), (2070, .union 1560 7),
  (578, .union 1561 7), (640, .union 1562 7), (640, .union 1564 7), (2164, .union 1568 7), (316, .union 1569 51),
  (817, .union 1569 58), (629, .union 1570 7), (101, .union 1570 30), (453, .union 1570 60), (193, .union 1572 535),
  (902, .union 1572 569), (88, .union 1572 572), (2020, .union 1576 7), (517, .union 1577 7), (578, .union 1578 7),
  (578, .union 1580 7), (2070, .union 1584 7), (644, .union 1585 7), (640, .union 1586 7), (640, .union 1588 7),
  (1663, .union 1592 7), (1842, .union 1792 7), (719, .union 1793 7), (769, .union 1794 7), (62, .union 1796 7),
  (242, .union 1796 46), (436, .union 1796 50), (29, .union 1796 62), (1606, .union 1800 7), (11, .union 1801 54),
  (72, .union 1802 37), (72, .union 1804 55), (1656, .union 1808 7), (72, .union 1809 22), (133, .union 1810 19),
  (133, .union 1812 55), (1157, .union 1816 7), (1606, .union 1824 7), (11, .union 1825 538), (72, .union 1826 7),
  (72, .union 1828 540), (1095, .union 1832 7), (1157, .union 1840 7), (2608, .union 1984 7), (203, .union 1985 7),
  (613, .union 1985 44), (888, .union 1986 7), (888, .union 1988 7), (2097, .union 1992 7), (2170, .union 2000 7),
  (90, .union 2008 19), (641, .union 2008 29), (291, .union 2008 44), (373, .union 2008 538), (2097, .union 2016 7),
  (1312, .union 2024 25), (861, .union 2032 21), (534, .union 2032 22), (11000, .known 2047), (6486, .known 2046),
  (6602, .known 2045), (6602, .known 2043), (8556, .known 2039), (8673, .known 2031), (8556, .known 2015),
  (893, .fixed 259 false), (893, .fixed 261 false), (932, .fixed 262 false), (1544, .fixed 265 false), (1583, .fixed 266 false),
  (1583, .fixed 268 false), (1583, .fixed 273 false), (1622, .fixed 274 false), (1622, .fixed 276 false), (2273, .fixed 280 false),
  (1544, .fixed 289 false), (1583, .fixed 290 false), (1583, .fixed 292 false), (2234, .fixed 296 false), (2273, .fixed 304 false),
  (1106, .fixed 515 false), (1106, .fixed 517 false), (1144, .fixed 518 false), (1757, .fixed 521 false), (1796, .fixed 522 false),
  (1796, .fixed 524 false), (1796, .fixed 529 false), (1835, .fixed 530 false), (1835, .fixed 532 false), (2486, .fixed 536 false),
  (1757, .fixed 545 false), (1796, .fixed 546 false), (1796, .fixed 548 false), (2447, .fixed 552 false), (2486, .fixed 560 false),
  (932, .fixed 1027 false), (932, .fixed 1029 false), (970, .fixed 1030 false), (1583, .fixed 1033 false), (1622, .fixed 1034 false),
  (1622, .fixed 1036 false), (1622, .fixed 1041 false), (1661, .fixed 1042 false), (1661, .fixed 1044 false), (2312, .fixed 1048 false),
  (1583, .fixed 1057 false), (1622, .fixed 1058 false), (1622, .fixed 1060 false), (2273, .fixed 1064 false), (2312, .fixed 1072 false),
  (137937, .fixed 7 true)]

def sixTree2Node9 : ShapeUnsat 11 sixTree2Shape sixTree2Fix9 :=
  .leaf sixTree2Combo9 (lpPass_from_elevenFast sixTree2Shape (shapeKnown 11 sixTree2Shape) sixTree2Fix9
    sixTree2Combo9 sixTree2Slots sixTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree2Node9

end UnionClosedBoundary.FiniteMask
