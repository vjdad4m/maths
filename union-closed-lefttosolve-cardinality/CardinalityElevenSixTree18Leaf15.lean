import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo15 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (12, .score 5),
  (12, .score 6), (15, .score 8), (15, .score 9), (15, .score 10), (18, .union 113 47),
  (25, .union 263 124), (45, .union 267 47), (21, .union 269 118), (99, .union 270 114), (9, .union 294 118),
  (53, .union 301 119), (96, .union 325 294), (47, .union 327 113), (47, .union 331 125), (43, .union 332 298),
  (47, .union 333 113), (85, .union 368 263), (9, .union 369 267), (65, .union 369 271), (74, .union 370 269),
  (9, .union 370 369), (50, .union 376 267), (18, .union 376 270), (15, .union 376 294), (34, .union 519 118),
  (22, .union 519 124), (13, .union 523 47), (31, .union 523 332), (17, .union 525 124), (77, .union 525 298),
  (79, .union 526 118), (21, .union 526 329), (15, .union 547 270), (35, .union 549 271), (51, .union 551 113),
  (2, .union 551 269), (103, .union 553 124), (17, .union 553 526), (53, .union 558 126), (47, .union 583 113),
  (4, .union 590 113), (27, .union 771 79), (24, .union 773 47), (91, .union 774 115), (48, .union 777 122),
  (43, .union 777 526), (28, .union 778 15), (17, .union 782 771), (8, .union 802 15), (36, .union 802 47),
  (14, .union 808 122), (30, .union 808 780), (115, .union 1031 114), (52, .union 1037 121), (62, .union 1059 778),
  (20, .union 1059 1035), (45, .union 1061 1035), (30, .union 1068 556), (53, .union 1069 79), (53, .union 1091 780),
  (2, .union 1093 1035), (43, .union 1094 771), (47, .union 1095 79), (5, .union 1098 771), (4, .union 1099 79),
  (43, .union 1099 590), (30, .union 1101 121), (9, .union 1136 115), (9, .union 1136 117), (65, .union 1136 525),
  (62, .union 1136 625), (76, .union 1140 122), (7, .union 1140 780), (21, .union 1144 625), (79, .union 1283 117),
  (12, .union 1283 122), (67, .union 1285 115), (24, .union 1285 118), (7, .union 1286 1094), (54, .union 1286 1097),
  (59, .union 1289 556), (32, .union 1289 1091), (24, .union 1290 1061), (62, .union 1292 117), (17, .union 1293 122),
  (17, .union 1294 117), (15, .union 1346 1035), (7, .union 1346 1286), (23, .union 1348 1286), (68, .union 1539 1098),
  (67, .union 1541 773), (24, .union 1541 1039), (85, .union 1542 121), (17, .union 1543 1101), (30, .union 1545 1039),
  (12, .union 1545 1091), (48, .union 1545 1094), (24, .union 1546 1098), (67, .union 1546 1290), (17, .union 1547 1061),
  (17, .union 1549 1035), (17, .union 1550 1035), (44, .union 1569 1031), (44, .union 1572 1035), (17, .union 1601 779),
  (6, .union 1601 1542), (23, .union 1608 1539), (191, .union 1792 15), (189, .union 1792 39), (189, .union 1792 43),
  (189, .union 1792 45), (189, .union 1792 46), (184, .union 1792 71), (184, .union 1792 75), (184, .union 1792 77),
  (184, .union 1792 78), (145, .union 1792 99), (145, .union 1792 101), (145, .union 1792 102), (83, .union 1792 103),
  (145, .union 1792 105), (145, .union 1792 106), (83, .union 1792 107), (145, .union 1792 108), (83, .union 1792 109),
  (83, .union 1792 110), (214, .union 1792 116), (214, .union 1792 120), (50, .union 1792 263), (55, .union 1792 267),
  (62, .union 1792 269), (27, .union 1792 270), (121, .union 1792 291), (121, .union 1792 293), (121, .union 1792 297),
  (121, .union 1792 300), (116, .union 1792 323), (20, .union 1792 325), (116, .union 1792 326), (95, .union 1792 329),
  (116, .union 1792 330), (18, .union 1792 332), (47, .union 1792 334), (77, .union 1792 353), (77, .union 1792 354),
  (77, .union 1792 356), (77, .union 1792 360), (61, .union 1792 368), (62, .union 1792 372), (103, .union 1792 519),
  (115, .union 1792 523), (100, .union 1792 527), (105, .union 1792 547), (86, .union 1792 549), (121, .union 1792 550),
  (121, .union 1792 554), (53, .union 1792 555), (30, .union 1792 556), (116, .union 1792 579), (116, .union 1792 581),
  (116, .union 1792 582), (93, .union 1792 585), (116, .union 1792 586), (116, .union 1792 588), (77, .union 1792 609),
  (77, .union 1792 610), (77, .union 1792 612), (77, .union 1792 616), (145, .union 1792 624), (83, .union 1792 626),
  (83, .union 1792 628), (83, .union 1792 632), (17, .union 1792 775), (17, .union 1792 781), (53, .union 1792 801),
  (8, .union 1792 802), (53, .union 1792 804), (8, .union 1792 808), (47, .union 1792 833), (47, .union 1792 834),
  (47, .union 1792 836), (47, .union 1792 840), (9, .union 1792 864), (108, .union 1792 1037), (159, .union 1792 1038),
  (45, .union 1792 1039), (16, .union 1792 1059), (35, .union 1792 1061), (121, .union 1792 1062), (53, .union 1792 1063),
  (121, .union 1792 1065), (121, .union 1792 1066), (73, .union 1792 1067), (91, .union 1792 1068), (18, .union 1792 1091),
  (114, .union 1792 1093), (18, .union 1792 1094), (61, .union 1792 1097), (18, .union 1792 1098), (116, .union 1792 1100),
  (47, .union 1792 1102), (77, .union 1792 1121), (77, .union 1792 1122), (77, .union 1792 1124), (77, .union 1792 1128),
  (83, .union 1792 1137), (83, .union 1792 1138), (62, .union 1792 1144), (17, .union 1792 1287), (17, .union 1792 1291),
  (29, .union 1792 1292), (53, .union 1792 1313), (53, .union 1792 1314), (53, .union 1792 1316), (53, .union 1792 1320),
  (47, .union 1792 1345), (25, .union 1792 1346), (25, .union 1792 1348), (47, .union 1792 1352), (9, .union 1792 1376),
  (91, .union 1792 1548), (8, .union 1792 1569), (53, .union 1792 1570), (8, .union 1792 1572), (53, .union 1792 1576),
  (25, .union 1792 1601), (47, .union 1792 1602), (47, .union 1792 1604), (25, .union 1792 1608), (148, .union 1792 1632),
  (23, .union 1793 332), (21, .union 1794 372), (2, .union 1794 556), (23, .union 1796 585), (23, .union 1800 1059),
  (53, .union 1804 1070), (36, .union 1920 295), (53, .union 1920 299), (36, .union 1920 302), (36, .union 1920 557),
  (47, .union 1920 587), (30, .union 1920 589), (17, .union 1921 557), (17, .union 1922 589), (17, .union 1924 302),
  (17, .union 1928 295), (1100, .known 2047), (841, .known 2046), (841, .known 2045), (841, .known 2043),
  (841, .known 2039), (1000, .known 2031), (1000, .known 1919), (158, .fixed 289 false), (158, .fixed 290 false),
  (158, .fixed 292 false), (158, .fixed 296 false), (154, .fixed 321 false), (154, .fixed 322 false), (154, .fixed 324 false),
  (154, .fixed 328 false), (158, .fixed 545 false), (158, .fixed 546 false), (158, .fixed 548 false), (158, .fixed 552 false),
  (154, .fixed 577 false), (154, .fixed 578 false), (154, .fixed 580 false), (154, .fixed 584 false), (158, .fixed 1057 false),
  (158, .fixed 1058 false), (158, .fixed 1060 false), (158, .fixed 1064 false), (154, .fixed 1089 false), (154, .fixed 1090 false),
  (154, .fixed 1092 false), (154, .fixed 1096 false), (188, .fixed 259 false), (188, .fixed 261 false), (188, .fixed 262 false),
  (188, .fixed 265 false), (188, .fixed 266 false), (188, .fixed 268 false), (188, .fixed 515 false), (188, .fixed 517 false),
  (188, .fixed 518 false), (188, .fixed 521 false), (188, .fixed 522 false), (188, .fixed 524 false), (188, .fixed 1027 false),
  (188, .fixed 1029 false), (188, .fixed 1030 false), (188, .fixed 1033 false), (188, .fixed 1034 false), (188, .fixed 1036 false),
  (211, .fixed 35 false), (211, .fixed 37 false), (211, .fixed 38 false), (211, .fixed 41 false), (211, .fixed 42 false),
  (211, .fixed 44 false), (207, .fixed 67 false), (207, .fixed 69 false), (207, .fixed 70 false), (207, .fixed 73 false),
  (207, .fixed 74 false), (207, .fixed 76 false), (135, .fixed 769 false), (135, .fixed 770 false), (135, .fixed 772 false),
  (135, .fixed 776 false), (135, .fixed 1281 false), (135, .fixed 1282 false), (135, .fixed 1284 false), (135, .fixed 1288 false),
  (135, .fixed 1537 false), (135, .fixed 1538 false), (135, .fixed 1540 false), (135, .fixed 1544 false), (105, .fixed 800 false),
  (101, .fixed 832 false), (105, .fixed 1312 false), (101, .fixed 1344 false), (105, .fixed 1568 false), (101, .fixed 1600 false),
  (241, .fixed 7 false), (241, .fixed 11 false), (241, .fixed 13 false), (241, .fixed 14 false), (177, .fixed 97 false),
  (177, .fixed 98 false), (177, .fixed 100 false), (177, .fixed 104 false), (124, .fixed 352 false), (124, .fixed 608 false),
  (124, .fixed 1120 false), (230, .fixed 112 false), (10237, .fixed 1792 true)]

def sixTree18Node15 : ShapeUnsat 11 sixTree18Shape sixTree18Fix15 :=
  .leaf sixTree18Combo15 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix15
    sixTree18Combo15 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node15

end UnionClosedBoundary.FiniteMask
