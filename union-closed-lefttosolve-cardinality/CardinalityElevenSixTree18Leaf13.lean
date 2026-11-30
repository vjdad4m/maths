import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo13 : ShapeLPCombo 11 := [
  (11, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (15, .score 5),
  (11, .score 6), (15, .score 8), (12, .score 9), (11, .score 10), (20, .union 75 71),
  (84, .union 77 71), (34, .union 105 102), (68, .union 106 45), (18, .union 106 71), (2, .union 108 99),
  (65, .union 113 15), (27, .union 113 47), (9, .union 113 71), (9, .union 113 106), (9, .union 113 108),
  (57, .union 116 75), (12, .union 116 101), (76, .union 116 102), (14, .union 263 106), (98, .union 263 108),
  (75, .union 267 101), (37, .union 267 105), (85, .union 269 99), (28, .union 269 110), (10, .union 270 46),
  (16, .union 270 105), (109, .union 270 120), (31, .union 271 120), (5, .union 333 113), (35, .union 523 114),
  (23, .union 558 126), (38, .union 583 113), (13, .union 777 71), (101, .union 801 15), (17, .union 801 46),
  (166, .union 801 78), (173, .union 801 79), (95, .union 801 115), (107, .union 801 117), (199, .union 801 118),
  (95, .union 801 121), (123, .union 801 122), (123, .union 801 124), (5, .union 801 327), (5, .union 801 331),
  (32, .union 801 334), (34, .union 801 353), (57, .union 801 354), (57, .union 801 356), (57, .union 801 360),
  (58, .union 801 370), (58, .union 801 372), (58, .union 801 376), (140, .union 801 519), (105, .union 801 523),
  (140, .union 801 525), (162, .union 801 526), (65, .union 801 527), (66, .union 801 590), (62, .union 801 609),
  (84, .union 801 610), (84, .union 801 612), (84, .union 801 616), (122, .union 801 624), (92, .union 801 626),
  (92, .union 801 628), (92, .union 801 632), (61, .union 801 771), (69, .union 801 773), (64, .union 801 774),
  (69, .union 801 777), (99, .union 801 778), (64, .union 801 780), (28, .union 801 782), (40, .union 802 624),
  (5, .union 802 774), (9, .union 802 801), (41, .union 804 368), (12, .union 804 780), (33, .union 808 625),
  (20, .union 808 780), (27, .union 833 771), (1, .union 838 778), (67, .union 1031 75), (20, .union 1037 833),
  (88, .union 1037 834), (39, .union 1037 840), (48, .union 1038 120), (4, .union 1063 113), (4, .union 1069 46),
  (46, .union 1095 46), (8, .union 1099 46), (74, .union 1102 801), (41, .union 1124 774), (42, .union 1128 1031),
  (11, .union 1128 1038), (38, .union 1128 1101), (169, .union 1136 801), (72, .union 1137 801), (100, .union 1138 801),
  (100, .union 1140 801), (100, .union 1144 801), (94, .union 1283 801), (94, .union 1285 368), (73, .union 1286 43),
  (43, .union 1286 116), (11, .union 1289 1124), (27, .union 1290 880), (39, .union 1290 1124), (8, .union 1291 1101),
  (116, .union 1292 801), (8, .union 1293 801), (5, .union 1313 777), (32, .union 1313 1035), (26, .union 1314 840),
  (33, .union 1316 1314), (60, .union 1320 77), (72, .union 1345 1038), (95, .union 1352 39), (38, .union 1376 1038),
  (35, .union 1392 43), (14, .union 1539 780), (47, .union 1539 836), (26, .union 1539 1316), (121, .union 1541 114),
  (95, .union 1542 1348), (42, .union 1543 801), (91, .union 1545 1122), (3, .union 1545 1354), (41, .union 1546 836),
  (68, .union 1546 1121), (8, .union 1546 1287), (32, .union 1547 114), (10, .union 1547 778), (19, .union 1548 833),
  (4, .union 1548 1067), (95, .union 1548 1346), (14, .union 1549 39), (28, .union 1549 45), (46, .union 1550 46),
  (5, .union 1550 1539), (9, .union 1569 840), (28, .union 1569 1539), (28, .union 1569 1545), (83, .union 1570 1289),
  (18, .union 1572 773), (31, .union 1572 864), (38, .union 1572 1031), (87, .union 1576 1035), (50, .union 1601 1290),
  (49, .union 1601 1542), (31, .union 1602 369), (31, .union 1602 625), (27, .union 1602 1035), (7, .union 1602 1354),
  (26, .union 1602 1548), (9, .union 1603 1356), (2, .union 1603 1546), (4, .union 1603 1570), (122, .union 1604 801),
  (15, .union 1605 801), (24, .union 1606 1546), (18, .union 1606 1550), (13, .union 1608 840), (73, .union 1608 1039),
  (36, .union 1608 1294), (15, .union 1609 801), (43, .union 1610 801), (43, .union 1612 801), (65, .union 1632 801),
  (69, .union 1648 801), (68, .union 1793 801), (91, .union 1794 801), (91, .union 1796 801), (5, .union 1798 801),
  (91, .union 1800 801), (5, .union 1802 801), (5, .union 1804 1099), (34, .union 1824 801), (1, .union 1825 842),
  (9, .union 1825 1350), (69, .union 1856 801), (13, .union 1920 45), (7, .union 1920 587), (38, .union 1920 589),
  (46, .union 1920 801), (31, .union 1920 1070), (34, .union 1920 1099), (72, .union 1921 801), (100, .union 1922 801),
  (100, .union 1924 801), (100, .union 1928 801), (31, .union 1952 587), (73, .union 1984 801), (1100, .known 2047),
  (765, .known 2046), (818, .known 2045), (818, .known 2043), (818, .known 2039), (1000, .known 2031),
  (1000, .known 1919), (115, .fixed 289 false), (133, .fixed 290 false), (133, .fixed 292 false), (133, .fixed 296 false),
  (142, .fixed 321 false), (160, .fixed 322 false), (160, .fixed 324 false), (160, .fixed 328 false), (137, .fixed 545 false),
  (154, .fixed 546 false), (154, .fixed 548 false), (154, .fixed 552 false), (164, .fixed 577 false), (181, .fixed 578 false),
  (181, .fixed 580 false), (181, .fixed 584 false), (142, .fixed 1057 false), (159, .fixed 1058 false), (159, .fixed 1060 false),
  (159, .fixed 1064 false), (169, .fixed 1089 false), (187, .fixed 1090 false), (187, .fixed 1092 false), (187, .fixed 1096 false),
  (159, .fixed 259 false), (159, .fixed 261 false), (177, .fixed 262 false), (159, .fixed 265 false), (177, .fixed 266 false),
  (177, .fixed 268 false), (181, .fixed 515 false), (181, .fixed 517 false), (198, .fixed 518 false), (181, .fixed 521 false),
  (198, .fixed 522 false), (198, .fixed 524 false), (186, .fixed 1027 false), (186, .fixed 1029 false), (203, .fixed 1030 false),
  (186, .fixed 1033 false), (203, .fixed 1034 false), (203, .fixed 1036 false), (156, .fixed 35 false), (156, .fixed 37 false),
  (174, .fixed 38 false), (156, .fixed 41 false), (174, .fixed 42 false), (174, .fixed 44 false), (184, .fixed 67 false),
  (184, .fixed 69 false), (201, .fixed 70 false), (184, .fixed 73 false), (201, .fixed 74 false), (201, .fixed 76 false),
  (139, .fixed 769 false), (157, .fixed 770 false), (157, .fixed 772 false), (157, .fixed 776 false), (145, .fixed 1281 false),
  (162, .fixed 1282 false), (162, .fixed 1284 false), (162, .fixed 1288 false), (166, .fixed 1537 false), (184, .fixed 1538 false),
  (184, .fixed 1540 false), (184, .fixed 1544 false), (113, .fixed 800 false), (140, .fixed 832 false), (118, .fixed 1312 false),
  (145, .fixed 1344 false), (139, .fixed 1568 false), (167, .fixed 1600 false), (200, .fixed 7 false), (200, .fixed 11 false),
  (200, .fixed 13 false), (218, .fixed 14 false), (139, .fixed 97 false), (157, .fixed 98 false), (157, .fixed 100 false),
  (157, .fixed 104 false), (116, .fixed 352 false), (137, .fixed 608 false), (142, .fixed 1120 false), (218, .fixed 112 false),
  (142, .fixed 1792 false), (56, .fixed 291 false), (56, .fixed 293 false), (79, .fixed 294 false), (56, .fixed 297 false),
  (79, .fixed 298 false), (79, .fixed 300 false), (91, .fixed 323 false), (91, .fixed 325 false), (113, .fixed 326 false),
  (91, .fixed 329 false), (113, .fixed 330 false), (113, .fixed 332 false), (83, .fixed 547 false), (83, .fixed 549 false),
  (106, .fixed 550 false), (83, .fixed 553 false), (106, .fixed 554 false), (106, .fixed 556 false), (118, .fixed 579 false),
  (118, .fixed 581 false), (141, .fixed 582 false), (118, .fixed 585 false), (141, .fixed 586 false), (141, .fixed 588 false),
  (90, .fixed 1059 false), (90, .fixed 1061 false), (113, .fixed 1062 false), (90, .fixed 1065 false), (113, .fixed 1066 false),
  (113, .fixed 1068 false), (125, .fixed 1091 false), (125, .fixed 1093 false), (148, .fixed 1094 false), (125, .fixed 1097 false),
  (148, .fixed 1098 false), (148, .fixed 1100 false), (5634, .fixed 801 true)]

def sixTree18Node13 : ShapeUnsat 11 sixTree18Shape sixTree18Fix13 :=
  .leaf sixTree18Combo13 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix13
    sixTree18Combo13 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node13

end UnionClosedBoundary.FiniteMask
