import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree2Combo11 : ShapeLPCombo 11 := [
  (203, .score 0), (203, .score 1), (64, .score 2), (64, .score 3), (64, .score 4),
  (65, .score 5), (225, .score 8), (50, .score 9), (63, .score 10), (183, .union 42 7),
  (871, .union 45 30), (179, .union 46 7), (186, .union 50 29), (380, .union 57 26), (252, .union 259 7),
  (712, .union 259 11), (1687, .union 259 13), (137, .union 259 19), (1443, .union 259 21), (1651, .union 259 22),
  (1037, .union 259 25), (1306, .union 259 26), (2661, .union 259 28), (1029, .union 259 29), (276, .union 259 35),
  (638, .union 259 37), (191, .union 259 39), (1680, .union 259 41), (674, .union 259 42), (2654, .union 259 44),
  (572, .union 259 45), (476, .union 259 46), (974, .union 259 49), (1380, .union 259 50), (2654, .union 259 52),
  (1048, .union 259 53), (2654, .union 259 56), (1048, .union 259 58), (2695, .union 259 60), (951, .union 259 61),
  (951, .union 259 62), (558, .union 261 259), (115, .union 262 50), (443, .union 262 259), (540, .union 265 259),
  (657, .union 268 259), (558, .union 273 259), (558, .union 274 259), (709, .union 276 38), (706, .union 276 49),
  (823, .union 280 42), (813, .union 284 14), (434, .union 289 259), (117, .union 289 276), (551, .union 290 259),
  (1525, .union 292 259), (708, .union 316 259), (477, .union 515 259), (322, .union 519 259), (322, .union 523 259),
  (287, .union 524 54), (2138, .union 524 259), (331, .union 524 515), (796, .union 525 312), (573, .union 526 304),
  (89, .union 526 525), (322, .union 531 259), (2756, .union 532 259), (757, .union 533 259), (2756, .union 536 259),
  (770, .union 537 54), (259, .union 537 259), (971, .union 538 38), (386, .union 538 54), (217, .union 538 308),
  (2826, .union 540 259), (1111, .union 541 259), (973, .union 542 259), (313, .union 547 259), (2749, .union 548 259),
  (776, .union 549 259), (790, .union 549 304), (852, .union 550 296), (2683, .union 552 259), (842, .union 553 259),
  (20, .union 553 296), (138, .union 553 542), (430, .union 554 35), (2818, .union 556 259), (574, .union 557 259),
  (851, .union 558 259), (2749, .union 560 259), (776, .union 561 259), (367, .union 561 550), (689, .union 562 525),
  (817, .union 562 533), (2818, .union 564 259), (939, .union 565 259), (162, .union 565 304), (244, .union 566 21),
  (487, .union 566 259), (2818, .union 568 259), (325, .union 569 259), (356, .union 569 268), (420, .union 569 279),
  (1101, .union 570 259), (2631, .union 572 259), (381, .union 573 259), (2025, .union 574 259), (653, .union 769 296),
  (653, .union 770 259), (1627, .union 772 259), (123, .union 773 259), (123, .union 774 259), (1627, .union 776 259),
  (123, .union 777 259), (123, .union 778 259), (1375, .union 780 259), (1627, .union 784 259), (123, .union 785 259),
  (123, .union 786 259), (545, .union 788 537), (498, .union 792 259), (347, .union 792 550), (176, .union 796 259),
  (1620, .union 800 259), (114, .union 801 259), (114, .union 802 259), (673, .union 804 37), (370, .union 804 566),
  (857, .union 812 259), (369, .union 816 37), (395, .union 816 53), (857, .union 820 259), (857, .union 824 259),
  (93, .union 828 259), (719, .union 1027 259), (208, .union 1031 259), (208, .union 1035 259), (2667, .union 1036 259),
  (1010, .union 1038 259), (245, .union 1038 284), (214, .union 1043 259), (2549, .union 1044 259), (119, .union 1044 792),
  (768, .union 1045 526), (692, .union 1045 796), (98, .union 1046 7), (914, .union 1046 300), (448, .union 1046 312),
  (2667, .union 1048 259), (434, .union 1049 259), (576, .union 1050 259), (2712, .union 1052 259), (972, .union 1053 259),
  (972, .union 1054 259), (199, .union 1059 259), (191, .union 1060 43), (392, .union 1060 58), (786, .union 1060 259),
  (18, .union 1060 265), (286, .union 1060 280), (987, .union 1060 1049), (1452, .union 1061 259), (1452, .union 1062 259),
  (2661, .union 1064 259), (1029, .union 1065 259), (11, .union 1066 19), (1063, .union 1066 57), (378, .union 1066 268),
  (2704, .union 1068 259), (908, .union 1069 259), (961, .union 1070 259), (2661, .union 1072 259), (36, .union 1073 22),
  (1029, .union 1074 259), (2704, .union 1076 259), (961, .union 1077 259), (961, .union 1078 259), (2704, .union 1080 259),
  (961, .union 1081 259), (961, .union 1082 259), (2492, .union 1084 259), (1203, .union 1085 259), (608, .union 1086 259),
  (564, .union 1281 19), (39, .union 1282 14), (525, .union 1282 259), (1538, .union 1284 259), (8, .union 1285 259),
  (8, .union 1286 259), (1538, .union 1288 259), (579, .union 1289 259), (8, .union 1290 259), (292, .union 1292 46),
  (558, .union 1292 266), (205, .union 1292 1038), (1538, .union 1296 259), (8, .union 1297 259), (8, .union 1298 259),
  (132, .union 1300 29), (1129, .union 1300 259), (621, .union 1308 259), (108, .union 1308 808), (1532, .union 1312 259),
  (322, .union 1316 534), (872, .union 1316 554), (59, .union 1316 562), (1252, .union 1320 534), (718, .union 1324 259),
  (664, .union 1332 259), (54, .union 1332 816), (54, .union 1336 14), (664, .union 1336 259), (215, .union 1340 259),
  (1788, .union 1537 259), (199, .union 1538 27), (330, .union 1538 300), (1259, .union 1538 1037), (264, .union 1539 259),
  (66, .union 1539 552), (2762, .union 1540 259), (738, .union 1541 259), (422, .union 1541 280), (423, .union 1541 1074),
  (199, .union 1542 23), (191, .union 1542 51), (2762, .union 1544 259), (930, .union 1545 1304), (330, .union 1546 279),
  (1252, .union 1546 1328), (2835, .union 1548 259), (238, .union 1549 259), (191, .union 1549 308), (144, .union 1549 526),
  (549, .union 1549 816), (1121, .union 1550 259), (2762, .union 1552 259), (738, .union 1553 259), (192, .union 1553 804),
  (321, .union 1554 25), (3, .union 1554 58), (1259, .union 1554 808), (2694, .union 1556 259), (141, .union 1556 268),
  (1121, .union 1557 259), (379, .union 1558 259), (412, .union 1558 792), (331, .union 1558 1304), (2835, .union 1560 259),
  (238, .union 1561 259), (884, .union 1561 1050), (1121, .union 1562 259), (2652, .union 1564 259), (405, .union 1565 259),
  (405, .union 1566 259), (580, .union 1568 30), (2176, .union 1568 259), (237, .union 1569 14), (1337, .union 1569 259),
  (158, .union 1570 1065), (1416, .union 1570 1073), (2826, .union 1572 259), (1111, .union 1573 259), (281, .union 1574 259),
  (830, .union 1574 788), (2826, .union 1576 259), (1111, .union 1577 259), (281, .union 1578 259), (565, .union 1578 553),
  (264, .union 1578 1065), (2642, .union 1580 259), (393, .union 1581 259), (393, .union 1582 259), (1997, .union 1584 259),
  (526, .union 1584 557), (54, .union 1584 1069), (206, .union 1584 1292), (1111, .union 1585 259), (1111, .union 1586 259),
  (2642, .union 1588 259), (393, .union 1589 259), (393, .union 1590 259), (2642, .union 1592 259), (393, .union 1593 259),
  (396, .union 1594 259), (2202, .union 1596 259), (328, .union 1792 25), (653, .union 1792 1545), (653, .union 1792 1553),
  (131, .union 1793 804), (131, .union 1794 259), (264, .union 1796 554), (423, .union 1796 561), (653, .union 1796 1542),
  (44, .union 1796 1584), (738, .union 1800 259), (105, .union 1800 1037), (540, .union 1800 1542), (878, .union 1804 259),
  (543, .union 1808 14), (495, .union 1808 46), (250, .union 1808 558), (95, .union 1808 1037), (878, .union 1812 259),
  (878, .union 1816 259), (377, .union 1820 259), (199, .union 1824 15), (105, .union 1824 29), (195, .union 1824 284),
  (836, .union 1824 308), (39, .union 1824 1049), (868, .union 1828 259), (868, .union 1832 259), (105, .union 1836 259),
  (868, .union 1840 259), (1039, .union 1844 259), (105, .union 1848 259), (2281, .union 1984 259), (1776, .union 1988 259),
  (1776, .union 1992 259), (1016, .union 1996 259), (1776, .union 2000 259), (1016, .union 2004 259), (1016, .union 2008 259),
  (1764, .union 2016 259), (1001, .union 2020 259), (1001, .union 2024 259), (1001, .union 2032 259), (11000, .known 2047),
  (5738, .known 2046), (5738, .known 2045), (8661, .known 2043), (8661, .known 2039), (8661, .known 2031),
  (8641, .known 2015), (233161, .fixed 259 true), (1782, .fixed 517 false), (1782, .fixed 518 false), (1782, .fixed 521 false),
  (1782, .fixed 522 false), (1782, .fixed 529 false), (1782, .fixed 530 false), (1775, .fixed 545 false), (1775, .fixed 546 false),
  (1693, .fixed 1029 false), (1693, .fixed 1030 false), (1693, .fixed 1033 false), (1693, .fixed 1034 false), (1693, .fixed 1041 false),
  (1693, .fixed 1042 false), (1687, .fixed 1057 false), (1687, .fixed 1058 false)]

def sixTree2Node11 : ShapeUnsat 11 sixTree2Shape sixTree2Fix11 :=
  .leaf sixTree2Combo11 (lpPass_from_elevenFast sixTree2Shape (shapeKnown 11 sixTree2Shape) sixTree2Fix11
    sixTree2Combo11 sixTree2Slots sixTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree2Node11

end UnionClosedBoundary.FiniteMask
