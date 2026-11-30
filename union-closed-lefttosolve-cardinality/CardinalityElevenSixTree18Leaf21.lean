import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo21 : ShapeLPCombo 11 := [
  (15, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (11, .score 5),
  (11, .score 6), (18, .score 8), (18, .score 9), (10, .score 10), (16, .union 98 13),
  (112, .union 99 11), (4, .union 104 13), (124, .union 116 13), (47, .union 120 7), (105, .union 121 15),
  (15, .union 267 75), (141, .union 270 97), (29, .union 334 11), (23, .union 334 271), (51, .union 352 267),
  (28, .union 356 267), (36, .union 356 270), (13, .union 356 271), (94, .union 368 269), (69, .union 370 11),
  (16, .union 519 360), (40, .union 523 45), (10, .union 523 75), (33, .union 523 354), (59, .union 525 376),
  (30, .union 526 298), (75, .union 526 360), (11, .union 527 356), (16, .union 550 7), (13, .union 553 525),
  (21, .union 553 527), (43, .union 554 519), (13, .union 554 523), (144, .union 624 7), (194, .union 769 14),
  (14, .union 769 39), (156, .union 769 43), (116, .union 769 45), (231, .union 769 46), (112, .union 769 47),
  (156, .union 769 71), (134, .union 769 75), (115, .union 769 77), (242, .union 769 78), (116, .union 769 79),
  (190, .union 769 98), (205, .union 769 100), (112, .union 769 101), (195, .union 769 102), (58, .union 769 103),
  (203, .union 769 104), (114, .union 769 105), (197, .union 769 106), (173, .union 769 107), (198, .union 769 108),
  (66, .union 769 109), (163, .union 769 110), (172, .union 769 112), (70, .union 769 113), (250, .union 769 114),
  (126, .union 769 116), (54, .union 769 117), (227, .union 769 118), (60, .union 769 119), (205, .union 769 120),
  (24, .union 769 121), (230, .union 769 122), (64, .union 769 123), (230, .union 769 124), (188, .union 769 125),
  (184, .union 769 126), (127, .union 769 127), (91, .union 769 263), (69, .union 769 291), (47, .union 769 293),
  (130, .union 769 294), (102, .union 769 298), (77, .union 769 300), (53, .union 769 302), (49, .union 769 323),
  (49, .union 769 325), (102, .union 769 326), (52, .union 769 329), (35, .union 769 334), (72, .union 769 352),
  (40, .union 769 354), (28, .union 769 370), (97, .union 769 372), (41, .union 769 376), (36, .union 769 519),
  (51, .union 769 547), (51, .union 769 549), (117, .union 769 550), (65, .union 769 556), (53, .union 769 579),
  (53, .union 769 581), (56, .union 769 585), (121, .union 769 586), (139, .union 769 588), (125, .union 769 608),
  (92, .union 769 610), (4, .union 769 612), (37, .union 769 618), (38, .union 769 620), (101, .union 769 626),
  (102, .union 769 628), (105, .union 769 632), (8, .union 770 46), (39, .union 770 330), (28, .union 772 326),
  (2, .union 772 558), (71, .union 774 117), (35, .union 775 616), (39, .union 776 332), (23, .union 776 554),
  (50, .union 776 582), (30, .union 778 302), (18, .union 780 330), (12, .union 782 612), (27, .union 802 769),
  (27, .union 804 769), (30, .union 808 769), (66, .union 832 14), (30, .union 834 769), (30, .union 836 769),
  (32, .union 840 769), (167, .union 1031 769), (62, .union 1035 558), (90, .union 1035 769), (168, .union 1037 769),
  (252, .union 1038 769), (18, .union 1039 586), (64, .union 1039 590), (22, .union 1039 769), (104, .union 1059 769),
  (104, .union 1061 769), (206, .union 1062 769), (72, .union 1063 769), (125, .union 1065 769), (208, .union 1066 769),
  (75, .union 1067 769), (208, .union 1068 769), (75, .union 1069 769), (176, .union 1070 769), (125, .union 1091 769),
  (95, .union 1093 769), (10, .union 1093 780), (208, .union 1094 769), (75, .union 1095 769), (86, .union 1097 769),
  (211, .union 1098 769), (78, .union 1099 769), (211, .union 1100 769), (78, .union 1101 769), (179, .union 1102 769),
  (181, .union 1120 769), (81, .union 1121 769), (164, .union 1122 769), (164, .union 1124 769), (122, .union 1126 769),
  (167, .union 1128 769), (125, .union 1130 769), (126, .union 1132 769), (219, .union 1136 769), (88, .union 1137 769),
  (189, .union 1138 769), (190, .union 1140 769), (135, .union 1142 769), (193, .union 1144 769), (139, .union 1146 769),
  (139, .union 1148 769), (58, .union 1281 612), (43, .union 1281 769), (66, .union 1282 13), (25, .union 1282 297),
  (75, .union 1282 800), (60, .union 1283 616), (15, .union 1284 354), (18, .union 1284 368), (75, .union 1284 526),
  (9, .union 1284 609), (29, .union 1284 770), (19, .union 1284 1039), (60, .union 1285 115), (68, .union 1286 39),
  (76, .union 1286 769), (13, .union 1288 77), (154, .union 1288 769), (5, .union 1289 14), (25, .union 1289 769),
  (2, .union 1289 1035), (1, .union 1289 1037), (146, .union 1290 769), (56, .union 1292 300), (87, .union 1292 582),
  (3, .union 1292 624), (65, .union 1294 115), (12, .union 1294 332), (19, .union 1294 553), (3, .union 1294 590),
  (50, .union 1312 769), (8, .union 1312 770), (16, .union 1313 1035), (99, .union 1314 769), (99, .union 1316 769),
  (43, .union 1318 769), (72, .union 1320 769), (30, .union 1320 1289), (46, .union 1322 769), (102, .union 1324 769),
  (133, .union 1344 769), (19, .union 1345 780), (102, .union 1346 769), (102, .union 1348 769), (46, .union 1350 769),
  (104, .union 1352 769), (49, .union 1354 769), (49, .union 1356 769), (42, .union 1376 769), (59, .union 1392 769),
  (28, .union 1537 39), (76, .union 1537 112), (25, .union 1538 558), (144, .union 1538 769), (64, .union 1539 556),
  (143, .union 1540 769), (9, .union 1541 14), (30, .union 1541 39), (21, .union 1541 1093), (3, .union 1542 326),
  (42, .union 1542 330), (15, .union 1542 1376), (5, .union 1544 353), (25, .union 1544 590), (8, .union 1544 769),
  (18, .union 1544 1059), (42, .union 1544 1097), (73, .union 1544 1312), (67, .union 1545 1542), (97, .union 1546 113),
  (4, .union 1546 556), (26, .union 1546 770), (19, .union 1546 1061), (4, .union 1546 1541), (3, .union 1547 769),
  (36, .union 1548 330), (70, .union 1548 769), (43, .union 1548 778), (3, .union 1549 556), (100, .union 1550 769),
  (5, .union 1550 1039), (134, .union 1568 769), (20, .union 1569 1542), (103, .union 1570 769), (103, .union 1572 769),
  (48, .union 1574 769), (105, .union 1576 769), (51, .union 1578 769), (51, .union 1580 769), (8, .union 1600 527),
  (48, .union 1600 769), (79, .union 1600 772), (22, .union 1601 780), (25, .union 1602 525), (76, .union 1602 769),
  (4, .union 1602 780), (106, .union 1604 769), (51, .union 1606 769), (108, .union 1608 769), (54, .union 1610 769),
  (54, .union 1612 769), (61, .union 1632 769), (64, .union 1648 769), (84, .union 1792 332), (1, .union 1792 832),
  (31, .union 1794 77), (10, .union 1794 832), (13, .union 1795 297), (12, .union 1796 297), (27, .union 1796 368),
  (2, .union 1796 554), (13, .union 1797 39), (18, .union 1800 612), (25, .union 1800 1540), (4, .union 1801 368),
  (56, .union 1801 554), (95, .union 1920 15), (38, .union 1922 769), (38, .union 1924 769), (159, .union 1928 769),
  (1100, .known 2047), (678, .known 2046), (872, .known 2045), (872, .known 2043), (878, .known 2039),
  (1000, .known 2031), (1000, .known 1919), (90, .fixed 289 false), (155, .fixed 290 false), (155, .fixed 292 false),
  (157, .fixed 296 false), (92, .fixed 321 false), (157, .fixed 322 false), (157, .fixed 324 false), (159, .fixed 328 false),
  (93, .fixed 545 false), (158, .fixed 546 false), (158, .fixed 548 false), (160, .fixed 552 false), (95, .fixed 577 false),
  (160, .fixed 578 false), (160, .fixed 580 false), (162, .fixed 584 false), (149, .fixed 1057 false), (214, .fixed 1058 false),
  (214, .fixed 1060 false), (216, .fixed 1064 false), (151, .fixed 1089 false), (216, .fixed 1090 false), (216, .fixed 1092 false),
  (218, .fixed 1096 false), (124, .fixed 259 false), (125, .fixed 261 false), (189, .fixed 262 false), (127, .fixed 265 false),
  (191, .fixed 266 false), (191, .fixed 268 false), (127, .fixed 515 false), (128, .fixed 517 false), (192, .fixed 518 false),
  (130, .fixed 521 false), (194, .fixed 522 false), (194, .fixed 524 false), (183, .fixed 1027 false), (184, .fixed 1029 false),
  (248, .fixed 1030 false), (185, .fixed 1033 false), (250, .fixed 1034 false), (250, .fixed 1036 false), (173, .fixed 35 false),
  (173, .fixed 37 false), (238, .fixed 38 false), (175, .fixed 41 false), (240, .fixed 42 false), (240, .fixed 44 false),
  (175, .fixed 67 false), (175, .fixed 69 false), (240, .fixed 70 false), (177, .fixed 73 false), (242, .fixed 74 false),
  (242, .fixed 76 false), (17660, .fixed 769 true)]

def sixTree18Node21 : ShapeUnsat 11 sixTree18Shape sixTree18Fix21 :=
  .leaf sixTree18Combo21 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix21
    sixTree18Combo21 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node21

end UnionClosedBoundary.FiniteMask
