import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo20 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (23, .score 5),
  (9, .score 6), (16, .score 8), (16, .score 9), (8, .score 10), (33, .union 102 45),
  (79, .union 263 106), (88, .union 263 112), (29, .union 267 47), (79, .union 267 108), (97, .union 269 39),
  (64, .union 269 45), (64, .union 270 46), (79, .union 270 101), (8, .union 270 107), (8, .union 270 109),
  (8, .union 270 110), (26, .union 271 43), (9, .union 352 43), (8, .union 519 112), (65, .union 519 323),
  (3, .union 519 356), (3, .union 519 360), (17, .union 519 368), (3, .union 527 353), (2, .union 585 46),
  (26, .union 585 326), (60, .union 608 14), (22, .union 775 14), (6, .union 782 582), (234, .union 800 7),
  (251, .union 800 11), (215, .union 800 13), (169, .union 800 14), (244, .union 800 15), (226, .union 800 71),
  (226, .union 800 75), (226, .union 800 77), (226, .union 800 78), (187, .union 800 79), (123, .union 800 97),
  (123, .union 800 98), (79, .union 800 99), (123, .union 800 100), (46, .union 800 102), (123, .union 800 104),
  (79, .union 800 105), (143, .union 800 113), (143, .union 800 114), (86, .union 800 115), (143, .union 800 116),
  (86, .union 800 117), (86, .union 800 118), (143, .union 800 120), (86, .union 800 121), (86, .union 800 122),
  (86, .union 800 124), (90, .union 800 271), (46, .union 800 291), (46, .union 800 293), (21, .union 800 294),
  (21, .union 800 297), (21, .union 800 298), (21, .union 800 300), (85, .union 800 323), (150, .union 800 325),
  (124, .union 800 326), (94, .union 800 327), (150, .union 800 329), (150, .union 800 330), (94, .union 800 331),
  (150, .union 800 332), (94, .union 800 333), (94, .union 800 334), (54, .union 800 352), (3, .union 800 354),
  (50, .union 800 368), (53, .union 800 519), (37, .union 800 523), (72, .union 800 525), (103, .union 800 526),
  (113, .union 800 527), (21, .union 800 547), (21, .union 800 549), (21, .union 800 550), (21, .union 800 553),
  (21, .union 800 554), (21, .union 800 556), (150, .union 800 579), (150, .union 800 581), (144, .union 800 582),
  (94, .union 800 583), (85, .union 800 585), (150, .union 800 586), (94, .union 800 587), (150, .union 800 588),
  (94, .union 800 589), (94, .union 800 590), (3, .union 800 612), (51, .union 800 624), (91, .union 800 771),
  (91, .union 800 773), (91, .union 800 774), (91, .union 800 777), (91, .union 800 778), (91, .union 800 780),
  (16, .union 800 782), (35, .union 832 13), (63, .union 832 43), (20, .union 832 800), (16, .union 833 7),
  (57, .union 833 800), (54, .union 834 800), (54, .union 836 800), (16, .union 840 46), (57, .union 840 800),
  (238, .union 1031 800), (238, .union 1035 800), (238, .union 1037 800), (238, .union 1038 800), (201, .union 1039 800),
  (91, .union 1059 800), (19, .union 1061 834), (22, .union 1062 779), (22, .union 1063 800), (91, .union 1065 800),
  (91, .union 1066 800), (5, .union 1067 523), (4, .union 1067 781), (4, .union 1067 800), (22, .union 1069 800),
  (22, .union 1070 800), (220, .union 1091 800), (220, .union 1093 800), (220, .union 1094 800), (179, .union 1095 800),
  (220, .union 1097 800), (220, .union 1098 800), (179, .union 1099 800), (220, .union 1100 800), (179, .union 1101 800),
  (179, .union 1102 800), (111, .union 1103 800), (18, .union 1121 781), (36, .union 1121 800), (19, .union 1121 836),
  (73, .union 1122 800), (73, .union 1124 800), (7, .union 1128 523), (9, .union 1128 525), (36, .union 1128 800),
  (137, .union 1136 800), (78, .union 1137 800), (78, .union 1138 800), (78, .union 1140 800), (78, .union 1144 800),
  (86, .union 1283 525), (3, .union 1283 609), (3, .union 1283 616), (32, .union 1283 800), (38, .union 1283 1120),
  (161, .union 1285 800), (161, .union 1286 800), (108, .union 1287 800), (89, .union 1289 800), (76, .union 1290 112),
  (31, .union 1290 800), (54, .union 1290 1120), (108, .union 1291 800), (40, .union 1292 523), (122, .union 1292 800),
  (18, .union 1293 519), (90, .union 1293 800), (18, .union 1294 523), (90, .union 1294 800), (72, .union 1312 1289),
  (14, .union 1313 800), (14, .union 1314 800), (14, .union 1316 800), (14, .union 1320 800), (23, .union 1344 1062),
  (91, .union 1344 1068), (143, .union 1345 800), (136, .union 1346 800), (86, .union 1347 800), (143, .union 1348 800),
  (86, .union 1349 800), (86, .union 1350 800), (143, .union 1352 800), (86, .union 1353 800), (86, .union 1354 800),
  (86, .union 1356 800), (161, .union 1539 800), (136, .union 1541 800), (25, .union 1541 1120), (136, .union 1542 800),
  (18, .union 1543 523), (90, .union 1543 800), (103, .union 1545 800), (59, .union 1545 1344), (161, .union 1546 800),
  (108, .union 1547 800), (161, .union 1548 800), (108, .union 1549 800), (108, .union 1550 800), (44, .union 1551 800),
  (46, .union 1568 1062), (25, .union 1568 1542), (14, .union 1569 800), (14, .union 1570 800), (14, .union 1572 800),
  (14, .union 1576 800), (15, .union 1600 46), (59, .union 1600 267), (3, .union 1600 608), (15, .union 1600 624),
  (72, .union 1600 1061), (8, .union 1600 1346), (143, .union 1601 800), (6, .union 1602 269), (114, .union 1602 800),
  (9, .union 1602 1067), (86, .union 1603 800), (8, .union 1604 103), (29, .union 1604 523), (106, .union 1604 800),
  (86, .union 1605 800), (86, .union 1606 800), (143, .union 1608 800), (86, .union 1609 800), (86, .union 1610 800),
  (86, .union 1612 800), (64, .union 1792 526), (62, .union 1792 800), (85, .union 1793 800), (137, .union 1794 800),
  (1, .union 1795 270), (13, .union 1795 800), (85, .union 1796 800), (14, .union 1797 523), (14, .union 1798 1602),
  (85, .union 1800 800), (14, .union 1801 800), (14, .union 1802 800), (14, .union 1804 800), (67, .union 1856 800),
  (149, .union 1920 800), (92, .union 1921 800), (92, .union 1922 800), (8, .union 1923 800), (92, .union 1924 800),
  (8, .union 1925 800), (8, .union 1926 800), (92, .union 1928 800), (8, .union 1929 800), (8, .union 1930 800),
  (8, .union 1932 800), (37, .union 1952 585), (3, .union 1952 610), (21, .union 1952 1128), (71, .union 1984 800),
  (1100, .known 2047), (851, .known 2046), (851, .known 2045), (851, .known 2043), (851, .known 2039),
  (1000, .known 2031), (1000, .known 1919), (77, .fixed 289 false), (77, .fixed 290 false), (77, .fixed 292 false),
  (77, .fixed 296 false), (177, .fixed 321 false), (177, .fixed 322 false), (177, .fixed 324 false), (177, .fixed 328 false),
  (77, .fixed 545 false), (77, .fixed 546 false), (77, .fixed 548 false), (77, .fixed 552 false), (177, .fixed 577 false),
  (177, .fixed 578 false), (177, .fixed 580 false), (177, .fixed 584 false), (132, .fixed 1057 false), (132, .fixed 1058 false),
  (132, .fixed 1060 false), (132, .fixed 1064 false), (232, .fixed 1089 false), (232, .fixed 1090 false), (232, .fixed 1092 false),
  (232, .fixed 1096 false), (191, .fixed 259 false), (191, .fixed 261 false), (191, .fixed 262 false), (191, .fixed 265 false),
  (191, .fixed 266 false), (191, .fixed 268 false), (191, .fixed 515 false), (191, .fixed 517 false), (191, .fixed 518 false),
  (191, .fixed 521 false), (191, .fixed 522 false), (191, .fixed 524 false), (246, .fixed 1027 false), (246, .fixed 1029 false),
  (246, .fixed 1030 false), (246, .fixed 1033 false), (246, .fixed 1034 false), (246, .fixed 1036 false), (136, .fixed 35 false),
  (136, .fixed 37 false), (136, .fixed 38 false), (136, .fixed 41 false), (136, .fixed 42 false), (136, .fixed 44 false),
  (237, .fixed 67 false), (237, .fixed 69 false), (237, .fixed 70 false), (237, .fixed 73 false), (237, .fixed 74 false),
  (237, .fixed 76 false), (132, .fixed 769 false), (132, .fixed 770 false), (132, .fixed 772 false), (132, .fixed 776 false),
  (186, .fixed 1281 false), (186, .fixed 1282 false), (186, .fixed 1284 false), (186, .fixed 1288 false), (186, .fixed 1537 false),
  (186, .fixed 1538 false), (186, .fixed 1540 false), (186, .fixed 1544 false), (18129, .fixed 800 true)]

def sixTree18Node20 : ShapeUnsat 11 sixTree18Shape sixTree18Fix20 :=
  .leaf sixTree18Combo20 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix20
    sixTree18Combo20 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node20

end UnionClosedBoundary.FiniteMask
