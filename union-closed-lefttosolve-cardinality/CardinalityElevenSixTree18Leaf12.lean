import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo12 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (13, .score 5),
  (13, .score 6), (11, .score 8), (11, .score 9), (11, .score 10), (18, .union 101 39),
  (85, .union 102 43), (79, .union 108 99), (9, .union 113 77), (9, .union 116 71), (57, .union 263 105),
  (47, .union 267 124), (126, .union 269 114), (126, .union 270 116), (31, .union 271 116), (45, .union 353 117),
  (75, .union 354 267), (45, .union 356 124), (3, .union 369 267), (45, .union 369 360), (32, .union 370 118),
  (30, .union 519 360), (88, .union 519 368), (12, .union 523 47), (11, .union 523 116), (97, .union 523 120),
  (78, .union 525 368), (32, .union 526 369), (81, .union 526 376), (10, .union 527 78), (45, .union 609 121),
  (75, .union 610 46), (1, .union 626 121), (92, .union 774 115), (10, .union 774 117), (19, .union 775 626),
  (24, .union 777 117), (92, .union 777 122), (78, .union 778 120), (19, .union 782 771), (41, .union 1031 75),
  (10, .union 1031 779), (100, .union 1035 78), (12, .union 1035 771), (13, .union 1035 774), (38, .union 1037 778),
  (116, .union 1038 773), (45, .union 1121 121), (30, .union 1121 780), (75, .union 1124 1031), (42, .union 1128 525),
  (21, .union 1128 527), (12, .union 1128 624), (30, .union 1136 609), (59, .union 1136 612), (48, .union 1136 616),
  (9, .union 1136 1038), (21, .union 1136 1039), (2, .union 1137 15), (16, .union 1137 612), (28, .union 1137 616),
  (13, .union 1138 117), (81, .union 1140 632), (32, .union 1144 118), (49, .union 1144 370), (12, .union 1283 372),
  (24, .union 1283 624), (81, .union 1283 625), (19, .union 1285 46), (28, .union 1285 118), (30, .union 1285 353),
  (13, .union 1285 526), (9, .union 1287 781), (66, .union 1289 1122), (50, .union 1290 880), (19, .union 1291 1285),
  (30, .union 1292 356), (6, .union 1292 523), (81, .union 1292 628), (5, .union 1293 525), (12, .union 1294 79),
  (8, .union 1294 519), (66, .union 1376 771), (69, .union 1392 1037), (19, .union 1539 880), (47, .union 1539 1289),
  (69, .union 1541 75), (16, .union 1542 46), (17, .union 1543 624), (2, .union 1543 1039), (66, .union 1545 864),
  (50, .union 1545 1286), (10, .union 1546 779), (9, .union 1546 1122), (47, .union 1546 1286), (3, .union 1546 1289),
  (47, .union 1546 1541), (1, .union 1547 71), (19, .union 1547 1037), (66, .union 1548 1290), (50, .union 1548 1539),
  (19, .union 1549 771), (19, .union 1550 1286), (66, .union 1632 71), (69, .union 1648 372), (27, .union 1793 71),
  (69, .union 1793 263), (10, .union 1793 781), (101, .union 1794 77), (6, .union 1794 99), (8, .union 1795 1039),
  (92, .union 1796 39), (15, .union 1796 1293), (8, .union 1797 1542), (8, .union 1798 71), (107, .union 1800 624),
  (8, .union 1801 624), (8, .union 1802 43), (8, .union 1804 1285), (13, .union 1824 15), (68, .union 1824 1138),
  (81, .union 1856 780), (17, .union 1920 43), (110, .union 1920 45), (67, .union 1920 101), (4, .union 1920 105),
  (24, .union 1921 105), (60, .union 1921 626), (35, .union 1921 1137), (6, .union 1922 108), (109, .union 1922 113),
  (5, .union 1922 780), (58, .union 1924 113), (50, .union 1924 114), (10, .union 1924 1287), (119, .union 1928 15),
  (88, .union 1952 1542), (85, .union 1984 106), (4, .union 1984 1542), (1100, .known 2047), (787, .known 2046),
  (787, .known 2045), (787, .known 2043), (787, .known 2039), (1000, .known 2031), (1000, .known 1919),
  (160, .fixed 289 false), (160, .fixed 290 false), (160, .fixed 292 false), (160, .fixed 296 false), (160, .fixed 321 false),
  (160, .fixed 322 false), (160, .fixed 324 false), (160, .fixed 328 false), (160, .fixed 545 false), (160, .fixed 546 false),
  (160, .fixed 548 false), (160, .fixed 552 false), (160, .fixed 577 false), (160, .fixed 578 false), (160, .fixed 580 false),
  (160, .fixed 584 false), (160, .fixed 1057 false), (160, .fixed 1058 false), (160, .fixed 1060 false), (160, .fixed 1064 false),
  (160, .fixed 1089 false), (160, .fixed 1090 false), (160, .fixed 1092 false), (160, .fixed 1096 false), (180, .fixed 259 false),
  (180, .fixed 261 false), (180, .fixed 262 false), (180, .fixed 265 false), (180, .fixed 266 false), (180, .fixed 268 false),
  (180, .fixed 515 false), (180, .fixed 517 false), (180, .fixed 518 false), (180, .fixed 521 false), (180, .fixed 522 false),
  (180, .fixed 524 false), (180, .fixed 1027 false), (180, .fixed 1029 false), (180, .fixed 1030 false), (180, .fixed 1033 false),
  (180, .fixed 1034 false), (180, .fixed 1036 false), (167, .fixed 35 false), (167, .fixed 37 false), (167, .fixed 38 false),
  (167, .fixed 41 false), (167, .fixed 42 false), (167, .fixed 44 false), (167, .fixed 67 false), (167, .fixed 69 false),
  (167, .fixed 70 false), (167, .fixed 73 false), (167, .fixed 74 false), (167, .fixed 76 false), (172, .fixed 769 false),
  (172, .fixed 770 false), (172, .fixed 772 false), (172, .fixed 776 false), (172, .fixed 1281 false), (172, .fixed 1282 false),
  (172, .fixed 1284 false), (172, .fixed 1288 false), (172, .fixed 1537 false), (172, .fixed 1538 false), (172, .fixed 1540 false),
  (172, .fixed 1544 false), (153, .fixed 800 false), (153, .fixed 832 false), (153, .fixed 1312 false), (153, .fixed 1344 false),
  (153, .fixed 1568 false), (153, .fixed 1600 false), (187, .fixed 7 false), (187, .fixed 11 false), (187, .fixed 13 false),
  (187, .fixed 14 false), (148, .fixed 97 false), (148, .fixed 98 false), (148, .fixed 100 false), (148, .fixed 104 false),
  (141, .fixed 352 false), (141, .fixed 608 false), (141, .fixed 1120 false), (219, .fixed 112 false), (165, .fixed 1792 false),
  (100, .fixed 291 false), (100, .fixed 293 false), (100, .fixed 294 false), (100, .fixed 297 false), (100, .fixed 298 false),
  (100, .fixed 300 false), (100, .fixed 323 false), (100, .fixed 325 false), (100, .fixed 326 false), (100, .fixed 329 false),
  (100, .fixed 330 false), (100, .fixed 332 false), (100, .fixed 547 false), (100, .fixed 549 false), (100, .fixed 550 false),
  (100, .fixed 553 false), (100, .fixed 554 false), (100, .fixed 556 false), (100, .fixed 579 false), (100, .fixed 581 false),
  (100, .fixed 582 false), (100, .fixed 585 false), (100, .fixed 586 false), (100, .fixed 588 false), (100, .fixed 1059 false),
  (100, .fixed 1061 false), (100, .fixed 1062 false), (100, .fixed 1065 false), (100, .fixed 1066 false), (100, .fixed 1068 false),
  (100, .fixed 1091 false), (100, .fixed 1093 false), (100, .fixed 1094 false), (100, .fixed 1097 false), (100, .fixed 1098 false),
  (100, .fixed 1100 false), (91, .fixed 801 false), (91, .fixed 802 false), (91, .fixed 804 false), (91, .fixed 808 false),
  (91, .fixed 833 false), (91, .fixed 834 false), (91, .fixed 836 false), (91, .fixed 840 false), (91, .fixed 1313 false),
  (91, .fixed 1314 false), (91, .fixed 1316 false), (91, .fixed 1320 false), (91, .fixed 1345 false), (91, .fixed 1346 false),
  (91, .fixed 1348 false), (91, .fixed 1352 false), (91, .fixed 1569 false), (91, .fixed 1570 false), (91, .fixed 1572 false),
  (91, .fixed 1576 false), (91, .fixed 1601 false), (91, .fixed 1602 false), (91, .fixed 1604 false), (91, .fixed 1608 false)]

def sixTree18Node12 : ShapeUnsat 11 sixTree18Shape sixTree18Fix12 :=
  .leaf sixTree18Combo12 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix12
    sixTree18Combo12 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node12

end UnionClosedBoundary.FiniteMask
