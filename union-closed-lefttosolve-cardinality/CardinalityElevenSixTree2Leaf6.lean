import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree2Combo6 : ShapeLPCombo 11 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (9, .score 3), (8, .score 4),
  (8, .score 5), (17, .score 8), (9, .score 9), (11, .score 10), (8, .union 30 15),
  (17, .union 43 30), (8, .union 43 39), (3, .union 51 39), (4, .union 51 45), (68, .union 263 15),
  (80, .union 263 23), (102, .union 263 29), (49, .union 263 30), (68, .union 263 39), (66, .union 263 43),
  (97, .union 263 45), (71, .union 263 46), (112, .union 263 51), (116, .union 263 54), (158, .union 263 57),
  (158, .union 263 58), (85, .union 263 60), (40, .union 267 263), (5, .union 269 29), (18, .union 269 45),
  (40, .union 270 46), (2, .union 275 263), (5, .union 277 53), (48, .union 278 263), (83, .union 281 263),
  (45, .union 282 60), (4, .union 282 270), (44, .union 284 30), (43, .union 284 277), (42, .union 291 275),
  (27, .union 293 263), (21, .union 293 269), (7, .union 294 46), (23, .union 519 298), (45, .union 523 312),
  (71, .union 526 312), (13, .union 526 519), (30, .union 531 526), (8, .union 534 531), (66, .union 538 523),
  (101, .union 539 263), (55, .union 540 298), (39, .union 541 263), (39, .union 542 263), (20, .union 547 297),
  (8, .union 547 519), (87, .union 549 306), (28, .union 550 525), (70, .union 550 537), (59, .union 553 534),
  (35, .union 554 308), (119, .union 554 533), (34, .union 555 279), (87, .union 556 305), (39, .union 557 263),
  (39, .union 558 263), (34, .union 561 534), (34, .union 562 525), (26, .union 562 537), (39, .union 563 263),
  (4, .union 564 271), (63, .union 564 297), (1, .union 564 298), (4, .union 564 300), (44, .union 565 263),
  (44, .union 566 263), (39, .union 568 59), (87, .union 569 263), (87, .union 570 263), (92, .union 572 263),
  (40, .union 771 564), (44, .union 773 525), (79, .union 777 53), (33, .union 778 564), (46, .union 778 568),
  (9, .union 780 525), (74, .union 780 531), (83, .union 785 300), (32, .union 786 549), (87, .union 788 547),
  (12, .union 792 564), (83, .union 801 538), (59, .union 802 537), (24, .union 802 540), (24, .union 808 53),
  (52, .union 1031 804), (87, .union 1035 263), (91, .union 1038 263), (91, .union 1043 568), (95, .union 1045 553),
  (95, .union 1046 561), (130, .union 1049 263), (86, .union 1050 263), (34, .union 1050 282), (2, .union 1050 291),
  (3, .union 1050 294), (5, .union 1051 61), (134, .union 1052 263), (10, .union 1053 61), (10, .union 1054 61),
  (91, .union 1059 263), (12, .union 1061 29), (83, .union 1061 263), (95, .union 1062 263), (130, .union 1065 263),
  (130, .union 1066 263), (134, .union 1068 263), (10, .union 1069 263), (10, .union 1070 263), (134, .union 1074 263),
  (138, .union 1076 263), (173, .union 1080 263), (16, .union 1283 263), (20, .union 1285 263), (20, .union 1286 263),
  (24, .union 1289 43), (31, .union 1289 294), (38, .union 1290 263), (59, .union 1292 263), (59, .union 1297 263),
  (59, .union 1298 263), (63, .union 1300 263), (98, .union 1304 263), (3, .union 1313 271), (56, .union 1313 816),
  (29, .union 1314 561), (32, .union 1316 519), (31, .union 1316 792), (98, .union 1320 562), (72, .union 1328 1037),
  (29, .union 1328 1314), (21, .union 1539 60), (66, .union 1539 556), (91, .union 1541 263), (91, .union 1542 263),
  (18, .union 1545 534), (22, .union 1545 550), (70, .union 1545 816), (17, .union 1545 1073), (11, .union 1546 60),
  (35, .union 1546 804), (80, .union 1546 1073), (115, .union 1548 27), (15, .union 1548 53), (5, .union 1549 538),
  (5, .union 1550 312), (98, .union 1553 808), (18, .union 1553 1037), (14, .union 1553 1290), (130, .union 1554 263),
  (5, .union 1555 312), (134, .union 1556 263), (10, .union 1558 1557), (169, .union 1560 263), (4, .union 1561 298),
  (26, .union 1561 1081), (15, .union 1561 1082), (5, .union 1561 1084), (3, .union 1561 1290), (38, .union 1562 1073),
  (15, .union 1562 1077), (58, .union 1564 263), (130, .union 1569 263), (130, .union 1570 263), (5, .union 1571 564),
  (51, .union 1572 786), (78, .union 1572 792), (5, .union 1572 1050), (2, .union 1573 531), (3, .union 1573 568),
  (5, .union 1573 1067), (10, .union 1574 1084), (169, .union 1576 263), (37, .union 1577 308), (6, .union 1577 556),
  (10, .union 1577 1075), (21, .union 1578 540), (31, .union 1578 1081), (58, .union 1580 263), (173, .union 1584 263),
  (58, .union 1585 263), (58, .union 1586 540), (19, .union 1588 308), (44, .union 1588 774), (15, .union 1592 1078),
  (43, .union 1592 1082), (47, .union 1592 1084), (9, .union 1793 61), (34, .union 1793 263), (7, .union 1793 294),
  (5, .union 1793 316), (10, .union 1794 61), (44, .union 1794 62), (59, .union 1796 263), (94, .union 1800 263),
  (98, .union 1808 263), (13, .union 1816 263), (98, .union 1824 263), (13, .union 1832 263), (18, .union 1840 568),
  (198, .union 1984 263), (57, .union 1985 263), (57, .union 1986 263), (63, .union 1988 263), (113, .union 1992 263),
  (119, .union 2000 263), (119, .union 2016 263), (7, .union 2032 54), (1100, .known 2047), (728, .known 2046),
  (728, .known 2045), (737, .known 2043), (819, .known 2039), (828, .known 2031), (828, .known 2015),
  (102, .fixed 259 false), (106, .fixed 261 false), (106, .fixed 262 false), (133, .fixed 265 false), (133, .fixed 266 false),
  (136, .fixed 268 false), (136, .fixed 273 false), (136, .fixed 274 false), (139, .fixed 276 false), (166, .fixed 280 false),
  (136, .fixed 289 false), (136, .fixed 290 false), (139, .fixed 292 false), (166, .fixed 296 false), (169, .fixed 304 false),
  (158, .fixed 515 false), (161, .fixed 517 false), (161, .fixed 518 false), (188, .fixed 521 false), (188, .fixed 522 false),
  (191, .fixed 524 false), (191, .fixed 529 false), (191, .fixed 530 false), (195, .fixed 532 false), (222, .fixed 536 false),
  (191, .fixed 545 false), (191, .fixed 546 false), (195, .fixed 548 false), (222, .fixed 552 false), (225, .fixed 560 false),
  (139, .fixed 1027 false), (142, .fixed 1029 false), (142, .fixed 1030 false), (169, .fixed 1033 false), (169, .fixed 1034 false),
  (173, .fixed 1036 false), (173, .fixed 1041 false), (173, .fixed 1042 false), (176, .fixed 1044 false), (203, .fixed 1048 false),
  (173, .fixed 1057 false), (173, .fixed 1058 false), (176, .fixed 1060 false), (203, .fixed 1064 false), (206, .fixed 1072 false),
  (131, .fixed 7 false), (158, .fixed 11 false), (161, .fixed 13 false), (161, .fixed 14 false), (161, .fixed 19 false),
  (164, .fixed 21 false), (164, .fixed 22 false), (191, .fixed 25 false), (191, .fixed 26 false), (195, .fixed 28 false),
  (161, .fixed 35 false), (164, .fixed 37 false), (164, .fixed 38 false), (191, .fixed 41 false), (191, .fixed 42 false),
  (195, .fixed 44 false), (195, .fixed 49 false), (195, .fixed 50 false), (198, .fixed 52 false), (225, .fixed 56 false),
  (133, .fixed 769 false), (133, .fixed 770 false), (136, .fixed 772 false), (163, .fixed 776 false), (166, .fixed 784 false),
  (166, .fixed 800 false), (114, .fixed 1281 false), (114, .fixed 1282 false), (117, .fixed 1284 false), (144, .fixed 1288 false),
  (148, .fixed 1296 false), (148, .fixed 1312 false), (169, .fixed 1537 false), (169, .fixed 1538 false), (173, .fixed 1540 false),
  (200, .fixed 1544 false), (203, .fixed 1552 false), (203, .fixed 1568 false), (144, .fixed 1792 false), (6686, .fixed 263 true)]

def sixTree2Node6 : ShapeUnsat 11 sixTree2Shape sixTree2Fix6 :=
  .leaf sixTree2Combo6 (lpPass_from_elevenFast sixTree2Shape (shapeKnown 11 sixTree2Shape) sixTree2Fix6
    sixTree2Combo6 sixTree2Slots sixTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree2Node6

end UnionClosedBoundary.FiniteMask
