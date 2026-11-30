import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree17Combo14 : ShapeLPCombo 11 := [
  (6, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (22, .score 5),
  (13, .score 7), (13, .score 8), (13, .score 9), (13, .score 10), (71, .union 135 47),
  (9, .union 135 54), (116, .union 135 57), (9, .union 139 51), (9, .union 141 53), (9, .union 142 54),
  (126, .union 177 51), (126, .union 178 58), (126, .union 180 53), (60, .union 184 57), (66, .union 184 60),
  (9, .union 263 55), (9, .union 267 59), (93, .union 270 45), (10, .union 270 53), (9, .union 270 54),
  (106, .union 271 62), (126, .union 305 141), (126, .union 306 139), (126, .union 308 142), (12, .union 312 135),
  (42, .union 312 141), (73, .union 312 142), (9, .union 519 55), (145, .union 519 263), (35, .union 523 46),
  (9, .union 523 57), (116, .union 523 60), (48, .union 523 267), (208, .union 525 269), (9, .union 526 62),
  (95, .union 526 270), (59, .union 527 39), (126, .union 562 267), (2, .union 688 15), (66, .union 688 271),
  (25, .union 783 399), (54, .union 897 263), (29, .union 899 43), (60, .union 900 526), (9, .union 901 59),
  (54, .union 904 519), (29, .union 905 61), (68, .union 1031 432), (126, .union 1031 561), (14, .union 1031 568),
  (9, .union 1035 59), (83, .union 1035 564), (68, .union 1035 816), (20, .union 1035 901), (29, .union 1035 902),
  (116, .union 1037 59), (29, .union 1037 908), (103, .union 1038 568), (37, .union 1038 897), (31, .union 1038 900),
  (37, .union 1038 904), (43, .union 1039 564), (9, .union 1039 568), (91, .union 1039 898), (29, .union 1039 906),
  (45, .union 1073 143), (9, .union 1076 55), (9, .union 1076 62), (126, .union 1080 143), (68, .union 1200 55),
  (19, .union 1328 62), (49, .union 1328 1037), (12, .union 1409 1073), (79, .union 1409 1076), (9, .union 1410 54),
  (82, .union 1410 61), (29, .union 1411 61), (91, .union 1412 1074), (4, .union 1413 1073), (25, .union 1413 1167),
  (29, .union 1414 526), (15, .union 1416 526), (45, .union 1416 527), (15, .union 1416 1037), (16, .union 1416 1073),
  (29, .union 1417 43), (29, .union 1418 58), (29, .union 1420 43), (68, .union 1584 527), (91, .union 1665 15),
  (17, .union 1666 15), (48, .union 1666 55), (26, .union 1666 1073), (22, .union 1667 1073), (6, .union 1667 1074),
  (66, .union 1668 139), (25, .union 1668 267), (29, .union 1669 1076), (29, .union 1670 54), (49, .union 1672 51),
  (42, .union 1672 63), (25, .union 1673 53), (4, .union 1673 61), (29, .union 1674 63), (29, .union 1676 141),
  (91, .union 1793 54), (10, .union 1794 39), (51, .union 1794 46), (30, .union 1794 58), (15, .union 1795 15),
  (11, .union 1795 46), (2, .union 1795 141), (51, .union 1796 15), (40, .union 1796 43), (15, .union 1797 53),
  (2, .union 1797 60), (5, .union 1797 63), (6, .union 1797 139), (29, .union 1798 46), (91, .union 1800 15),
  (29, .union 1801 54), (29, .union 1802 39), (29, .union 1804 1074), (33, .union 1920 45), (29, .union 1984 39),
  (1100, .known 2047), (864, .known 2046), (864, .known 2045), (864, .known 2043), (864, .known 2039),
  (1000, .known 2031), (1000, .known 1983), (218, .fixed 131 false), (218, .fixed 133 false), (218, .fixed 134 false),
  (218, .fixed 137 false), (218, .fixed 138 false), (218, .fixed 140 false), (218, .fixed 259 false), (218, .fixed 261 false),
  (218, .fixed 262 false), (218, .fixed 265 false), (218, .fixed 266 false), (218, .fixed 268 false), (218, .fixed 515 false),
  (218, .fixed 517 false), (218, .fixed 518 false), (218, .fixed 521 false), (218, .fixed 522 false), (218, .fixed 524 false),
  (218, .fixed 1027 false), (218, .fixed 1029 false), (218, .fixed 1030 false), (218, .fixed 1033 false), (218, .fixed 1034 false),
  (218, .fixed 1036 false), (173, .fixed 385 false), (173, .fixed 386 false), (173, .fixed 388 false), (173, .fixed 392 false),
  (173, .fixed 641 false), (173, .fixed 642 false), (173, .fixed 644 false), (173, .fixed 648 false), (173, .fixed 769 false),
  (173, .fixed 770 false), (173, .fixed 772 false), (173, .fixed 776 false), (173, .fixed 1153 false), (173, .fixed 1154 false),
  (173, .fixed 1156 false), (173, .fixed 1160 false), (173, .fixed 1281 false), (173, .fixed 1282 false), (173, .fixed 1284 false),
  (173, .fixed 1288 false), (173, .fixed 1537 false), (173, .fixed 1538 false), (173, .fixed 1540 false), (173, .fixed 1544 false),
  (109, .fixed 161 false), (109, .fixed 162 false), (109, .fixed 164 false), (109, .fixed 168 false), (109, .fixed 289 false),
  (109, .fixed 290 false), (109, .fixed 292 false), (109, .fixed 296 false), (109, .fixed 545 false), (109, .fixed 546 false),
  (109, .fixed 548 false), (109, .fixed 552 false), (109, .fixed 1057 false), (109, .fixed 1058 false), (109, .fixed 1060 false),
  (109, .fixed 1064 false), (155, .fixed 35 false), (155, .fixed 37 false), (155, .fixed 38 false), (155, .fixed 41 false),
  (155, .fixed 42 false), (155, .fixed 44 false), (64, .fixed 416 false), (64, .fixed 672 false), (64, .fixed 800 false),
  (64, .fixed 1184 false), (64, .fixed 1312 false), (64, .fixed 1568 false), (264, .fixed 7 false), (264, .fixed 11 false),
  (264, .fixed 13 false), (264, .fixed 14 false), (200, .fixed 49 false), (200, .fixed 50 false), (200, .fixed 52 false),
  (200, .fixed 56 false), (127, .fixed 896 false), (127, .fixed 1408 false), (127, .fixed 1664 false), (127, .fixed 1792 false),
  (155, .fixed 176 false), (155, .fixed 304 false), (155, .fixed 560 false), (155, .fixed 1072 false), (149, .fixed 387 false),
  (149, .fixed 389 false), (149, .fixed 390 false), (149, .fixed 393 false), (149, .fixed 394 false), (149, .fixed 396 false),
  (149, .fixed 643 false), (149, .fixed 645 false), (149, .fixed 646 false), (149, .fixed 649 false), (149, .fixed 650 false),
  (149, .fixed 652 false), (149, .fixed 771 false), (149, .fixed 773 false), (149, .fixed 774 false), (149, .fixed 777 false),
  (149, .fixed 778 false), (149, .fixed 780 false), (149, .fixed 1155 false), (149, .fixed 1157 false), (149, .fixed 1158 false),
  (149, .fixed 1161 false), (149, .fixed 1162 false), (149, .fixed 1164 false), (149, .fixed 1283 false), (149, .fixed 1285 false),
  (149, .fixed 1286 false), (149, .fixed 1289 false), (149, .fixed 1290 false), (149, .fixed 1292 false), (149, .fixed 1539 false),
  (149, .fixed 1541 false), (149, .fixed 1542 false), (149, .fixed 1545 false), (149, .fixed 1546 false), (149, .fixed 1548 false),
  (68, .fixed 163 false), (68, .fixed 165 false), (68, .fixed 166 false), (68, .fixed 169 false), (68, .fixed 170 false),
  (68, .fixed 172 false), (68, .fixed 291 false), (68, .fixed 293 false), (68, .fixed 294 false), (68, .fixed 297 false),
  (68, .fixed 298 false), (68, .fixed 300 false), (67, .fixed 547 false), (67, .fixed 549 false), (67, .fixed 550 false),
  (67, .fixed 553 false), (67, .fixed 554 false), (67, .fixed 556 false), (68, .fixed 1059 false), (68, .fixed 1061 false),
  (68, .fixed 1062 false), (68, .fixed 1065 false), (68, .fixed 1066 false), (68, .fixed 1068 false), (9, .fixed 417 false),
  (9, .fixed 418 false), (9, .fixed 420 false), (9, .fixed 424 false), (9, .fixed 673 false), (9, .fixed 674 false),
  (9, .fixed 676 false), (9, .fixed 680 false), (9, .fixed 801 false), (9, .fixed 802 false), (9, .fixed 804 false),
  (9, .fixed 808 false), (9, .fixed 1185 false), (9, .fixed 1186 false), (9, .fixed 1188 false), (9, .fixed 1192 false),
  (9, .fixed 1313 false), (9, .fixed 1314 false), (9, .fixed 1316 false), (9, .fixed 1320 false), (9, .fixed 1569 false),
  (9, .fixed 1570 false), (9, .fixed 1572 false), (9, .fixed 1576 false), (197, .fixed 179 false), (197, .fixed 181 false),
  (71, .fixed 182 false), (131, .fixed 185 false), (197, .fixed 186 false), (138, .fixed 188 false), (71, .fixed 307 false),
  (71, .fixed 309 false), (71, .fixed 310 false), (71, .fixed 313 false), (71, .fixed 314 false), (71, .fixed 316 false),
  (71, .fixed 563 false), (71, .fixed 565 false), (71, .fixed 566 false), (71, .fixed 569 false), (71, .fixed 570 false),
  (71, .fixed 572 false), (71, .fixed 1075 false), (71, .fixed 1077 false), (71, .fixed 1078 false), (71, .fixed 1081 false),
  (71, .fixed 1082 false), (71, .fixed 1084 false), (100, .fixed 391 false), (100, .fixed 395 false), (100, .fixed 397 false),
  (100, .fixed 398 false), (100, .fixed 647 false), (100, .fixed 651 false), (100, .fixed 653 false), (100, .fixed 654 false),
  (245, .fixed 775 false), (148, .fixed 779 false), (308, .fixed 781 false), (195, .fixed 782 false), (100, .fixed 1159 false),
  (100, .fixed 1163 false), (100, .fixed 1165 false), (100, .fixed 1166 false), (100, .fixed 1287 false), (100, .fixed 1291 false),
  (100, .fixed 1293 false), (100, .fixed 1294 false), (100, .fixed 1543 false), (100, .fixed 1547 false), (100, .fixed 1549 false),
  (100, .fixed 1550 false)]

def sixTree17Node14 : ShapeUnsat 11 sixTree17Shape sixTree17Fix14 :=
  .leaf sixTree17Combo14 (lpPass_from_elevenFast sixTree17Shape (shapeKnown 11 sixTree17Shape) sixTree17Fix14
    sixTree17Combo14 sixTree17Slots sixTree17Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree17Node14

end UnionClosedBoundary.FiniteMask
