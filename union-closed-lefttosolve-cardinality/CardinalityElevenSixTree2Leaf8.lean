import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree2Combo8 : ShapeLPCombo 11 := [
  (182, .score 0), (86, .score 1), (86, .score 2), (86, .score 3), (86, .score 4),
  (86, .score 5), (193, .score 8), (101, .score 9), (95, .score 10), (796, .union 30 29),
  (478, .union 43 30), (248, .union 46 29), (220, .union 47 30), (864, .union 270 15), (83, .union 270 269),
  (83, .union 275 60), (916, .union 278 60), (8, .union 282 39), (13, .union 282 46), (83, .union 291 60),
  (579, .union 294 46), (55, .union 551 539), (55, .union 557 555), (55, .union 569 62), (938, .union 570 51),
  (1016, .union 769 31), (1908, .union 769 54), (220, .union 769 55), (220, .union 769 59), (102, .union 769 286),
  (83, .union 769 297), (757, .union 769 298), (757, .union 769 300), (681, .union 769 302), (83, .union 769 305),
  (757, .union 769 306), (757, .union 769 308), (102, .union 769 310), (947, .union 769 312), (102, .union 769 314),
  (307, .union 769 519), (307, .union 769 523), (370, .union 769 525), (1773, .union 769 526), (497, .union 769 531),
  (434, .union 769 533), (1773, .union 769 534), (55, .union 769 535), (370, .union 769 537), (1773, .union 769 538),
  (1773, .union 769 540), (55, .union 769 541), (1111, .union 769 542), (307, .union 769 547), (909, .union 769 549),
  (1773, .union 769 550), (909, .union 769 553), (1773, .union 769 554), (1773, .union 769 556), (1111, .union 769 558),
  (909, .union 769 561), (1773, .union 769 562), (1773, .union 769 564), (1111, .union 769 566), (1583, .union 769 568),
  (1111, .union 769 572), (541, .union 770 53), (155, .union 770 525), (345, .union 770 537), (190, .union 770 568),
  (63, .union 772 300), (602, .union 772 523), (73, .union 772 537), (812, .union 774 769), (190, .union 776 306),
  (412, .union 776 531), (476, .union 776 533), (812, .union 778 769), (749, .union 780 769), (63, .union 780 770),
  (162, .union 784 298), (127, .union 784 300), (622, .union 786 769), (63, .union 786 772), (63, .union 786 776),
  (686, .union 788 769), (63, .union 788 776), (749, .union 792 769), (28, .union 800 298), (602, .union 800 519),
  (63, .union 800 786), (63, .union 800 788), (63, .union 800 792), (812, .union 802 769), (173, .union 808 53),
  (961, .union 1031 769), (961, .union 1035 46), (55, .union 1037 565), (961, .union 1043 769), (961, .union 1045 769),
  (399, .union 1046 27), (1044, .union 1046 45), (190, .union 1046 308), (121, .union 1046 537), (83, .union 1050 277),
  (83, .union 1050 293), (119, .union 1051 769), (634, .union 1052 39), (119, .union 1053 769), (1174, .union 1054 769),
  (801, .union 1059 1050), (106, .union 1061 46), (919, .union 1062 57), (15, .union 1062 1038), (1810, .union 1066 1038),
  (756, .union 1068 1049), (108, .union 1068 1061), (961, .union 1068 1065), (1187, .union 1069 769), (2999, .union 1070 769),
  (83, .union 1074 263), (32, .union 1074 278), (83, .union 1074 281), (368, .union 1074 294), (947, .union 1076 284),
  (55, .union 1078 563), (106, .union 1080 51), (160, .union 1080 1059), (311, .union 1080 1061), (359, .union 1281 1080),
  (332, .union 1282 1076), (617, .union 1284 58), (331, .union 1284 1050), (436, .union 1284 1061), (227, .union 1286 1050),
  (351, .union 1286 1052), (286, .union 1286 1076), (83, .union 1288 267), (27, .union 1288 1062), (394, .union 1288 1074),
  (260, .union 1288 1076), (864, .union 1292 1074), (307, .union 1296 53), (125, .union 1298 57), (566, .union 1300 43),
  (298, .union 1300 1050), (864, .union 1304 1062), (414, .union 1312 30), (813, .union 1312 58), (157, .union 1312 570),
  (864, .union 1314 769), (864, .union 1316 769), (864, .union 1320 769), (864, .union 1328 769), (515, .union 1537 769),
  (626, .union 1537 804), (70, .union 1537 1046), (144, .union 1537 1073), (543, .union 1538 772), (262, .union 1538 800),
  (812, .union 1538 816), (410, .union 1538 1073), (826, .union 1539 60), (16, .union 1540 570), (205, .union 1540 1049),
  (15, .union 1540 1066), (887, .union 1540 1282), (165, .union 1540 1288), (739, .union 1540 1298), (826, .union 1541 1052),
  (478, .union 1542 58), (15, .union 1542 1052), (888, .union 1542 1080), (309, .union 1542 1288), (180, .union 1544 15),
  (402, .union 1544 39), (926, .union 1544 282), (353, .union 1544 1281), (165, .union 1544 1282), (97, .union 1545 800),
  (729, .union 1545 1296), (1690, .union 1546 769), (1044, .union 1548 23), (645, .union 1548 27), (23, .union 1550 53),
  (384, .union 1550 525), (602, .union 1550 547), (1221, .union 1552 769), (50, .union 1552 770), (119, .union 1552 1047),
  (119, .union 1552 1063), (119, .union 1552 1067), (119, .union 1552 1075), (119, .union 1552 1077), (15, .union 1552 1078),
  (119, .union 1552 1081), (15, .union 1552 1082), (15, .union 1552 1084), (186, .union 1553 804), (639, .union 1553 808),
  (1690, .union 1554 769), (1690, .union 1556 769), (1009, .union 1558 769), (1690, .union 1560 769), (1009, .union 1562 769),
  (145, .union 1564 1288), (864, .union 1564 1290), (2026, .union 1568 769), (826, .union 1569 769), (1690, .union 1570 769),
  (1055, .union 1572 784), (165, .union 1572 800), (122, .union 1572 1073), (348, .union 1572 1296), (1009, .union 1574 769),
  (1690, .union 1576 769), (1009, .union 1578 769), (1009, .union 1580 769), (1690, .union 1584 769), (97, .union 1585 769),
  (1009, .union 1586 769), (1009, .union 1588 769), (1009, .union 1592 769), (220, .union 1792 61), (1003, .union 1792 62),
  (55, .union 1792 527), (122, .union 1793 62), (139, .union 1793 776), (119, .union 1793 1039), (729, .union 1794 769),
  (729, .union 1796 769), (1690, .union 1798 769), (729, .union 1800 769), (729, .union 1808 1084), (96, .union 1824 62),
  (633, .union 1824 769), (1104, .union 1825 1078), (1160, .union 1825 1082), (97, .union 1826 769), (102, .union 1984 316),
  (906, .union 1984 1037), (286, .union 1984 1073), (431, .union 1984 1084), (830, .union 1986 769), (830, .union 1988 769),
  (830, .union 1992 769), (830, .union 2000 769), (830, .union 2016 769), (11000, .known 2047), (6181, .known 2046),
  (8196, .known 2045), (8196, .known 2043), (8196, .known 2039), (8196, .known 2031), (8196, .known 2015),
  (777, .fixed 259 false), (777, .fixed 261 false), (1449, .fixed 262 false), (777, .fixed 265 false), (1449, .fixed 266 false),
  (1449, .fixed 268 false), (777, .fixed 273 false), (1449, .fixed 274 false), (1449, .fixed 276 false), (1449, .fixed 280 false),
  (777, .fixed 289 false), (1449, .fixed 290 false), (1449, .fixed 292 false), (1449, .fixed 296 false), (1449, .fixed 304 false),
  (1419, .fixed 515 false), (1419, .fixed 517 false), (2091, .fixed 518 false), (1419, .fixed 521 false), (2091, .fixed 522 false),
  (2091, .fixed 524 false), (1419, .fixed 529 false), (2091, .fixed 530 false), (2091, .fixed 532 false), (2091, .fixed 536 false),
  (1419, .fixed 545 false), (2091, .fixed 546 false), (2091, .fixed 548 false), (2091, .fixed 552 false), (2091, .fixed 560 false),
  (1460, .fixed 1027 false), (1460, .fixed 1029 false), (2132, .fixed 1030 false), (1460, .fixed 1033 false), (2132, .fixed 1034 false),
  (2132, .fixed 1036 false), (1460, .fixed 1041 false), (2132, .fixed 1042 false), (2132, .fixed 1044 false), (2132, .fixed 1048 false),
  (1460, .fixed 1057 false), (2132, .fixed 1058 false), (2132, .fixed 1060 false), (2132, .fixed 1064 false), (2132, .fixed 1072 false),
  (1524, .fixed 7 false), (1524, .fixed 11 false), (1524, .fixed 13 false), (2196, .fixed 14 false), (1524, .fixed 19 false),
  (1524, .fixed 21 false), (2196, .fixed 22 false), (1524, .fixed 25 false), (2196, .fixed 26 false), (2196, .fixed 28 false),
  (1524, .fixed 35 false), (1524, .fixed 37 false), (2196, .fixed 38 false), (1524, .fixed 41 false), (2196, .fixed 42 false),
  (2196, .fixed 44 false), (1524, .fixed 49 false), (2196, .fixed 50 false), (2196, .fixed 52 false), (2196, .fixed 56 false),
  (85757, .fixed 769 true)]

def sixTree2Node8 : ShapeUnsat 11 sixTree2Shape sixTree2Fix8 :=
  .leaf sixTree2Combo8 (lpPass_from_elevenFast sixTree2Shape (shapeKnown 11 sixTree2Shape) sixTree2Fix8
    sixTree2Combo8 sixTree2Slots sixTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree2Node8

end UnionClosedBoundary.FiniteMask
