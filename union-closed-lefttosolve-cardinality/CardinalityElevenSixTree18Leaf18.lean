import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo18 : ShapeLPCombo 11 := [
  (14, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (20, .score 5),
  (20, .score 6), (9, .score 8), (9, .score 9), (7, .score 10), (189, .union 97 15),
  (71, .union 97 39), (71, .union 97 43), (71, .union 97 45), (67, .union 97 71), (67, .union 97 75),
  (67, .union 97 77), (86, .union 97 78), (11, .union 102 97), (4, .union 104 46), (11, .union 106 97),
  (11, .union 108 97), (11, .union 113 46), (74, .union 114 97), (74, .union 116 97), (74, .union 120 97),
  (171, .union 263 97), (74, .union 267 97), (171, .union 269 97), (234, .union 270 97), (122, .union 271 97),
  (53, .union 291 97), (53, .union 293 97), (116, .union 294 97), (53, .union 297 97), (116, .union 298 97),
  (61, .union 300 97), (54, .union 302 97), (49, .union 323 97), (49, .union 325 97), (15, .union 326 97),
  (49, .union 329 97), (111, .union 330 97), (69, .union 332 97), (42, .union 332 112), (49, .union 334 97),
  (54, .union 352 300), (56, .union 368 97), (149, .union 519 97), (117, .union 523 97), (32, .union 525 78),
  (126, .union 525 97), (234, .union 526 97), (122, .union 527 97), (53, .union 547 97), (53, .union 549 97),
  (41, .union 550 97), (52, .union 550 267), (22, .union 550 519), (53, .union 553 97), (116, .union 554 97),
  (64, .union 556 97), (54, .union 558 97), (118, .union 579 97), (49, .union 581 97), (111, .union 582 97),
  (49, .union 585 97), (69, .union 586 97), (43, .union 586 112), (111, .union 588 97), (49, .union 590 97),
  (54, .union 608 326), (56, .union 624 97), (153, .union 771 97), (153, .union 773 97), (216, .union 774 97),
  (100, .union 775 97), (137, .union 777 97), (216, .union 778 97), (100, .union 779 97), (216, .union 780 97),
  (100, .union 781 97), (176, .union 782 97), (35, .union 801 97), (16, .union 802 46), (81, .union 802 97),
  (16, .union 804 46), (81, .union 804 97), (32, .union 806 97), (98, .union 808 97), (32, .union 810 97),
  (32, .union 812 97), (31, .union 833 97), (93, .union 834 97), (93, .union 836 97), (27, .union 838 97),
  (93, .union 840 97), (27, .union 842 97), (27, .union 844 97), (20, .union 1031 97), (11, .union 1035 78),
  (125, .union 1035 97), (42, .union 1035 326), (187, .union 1037 97), (217, .union 1038 97), (16, .union 1039 46),
  (90, .union 1039 97), (69, .union 1059 97), (69, .union 1061 97), (131, .union 1062 97), (69, .union 1065 97),
  (92, .union 1066 97), (92, .union 1068 97), (35, .union 1068 1039), (74, .union 1070 97), (64, .union 1091 97),
  (64, .union 1093 97), (127, .union 1094 97), (64, .union 1097 97), (61, .union 1098 97), (41, .union 1098 1031),
  (8, .union 1098 1035), (52, .union 1102 97), (16, .union 1102 777), (9, .union 1122 97), (9, .union 1124 97),
  (9, .union 1128 97), (71, .union 1136 97), (169, .union 1283 97), (169, .union 1285 97), (231, .union 1286 97),
  (119, .union 1287 97), (83, .union 1289 97), (60, .union 1289 1100), (231, .union 1290 97), (119, .union 1291 97),
  (231, .union 1292 97), (119, .union 1293 97), (196, .union 1294 97), (42, .union 1295 97), (51, .union 1313 97),
  (113, .union 1314 97), (27, .union 1316 97), (32, .union 1316 112), (54, .union 1316 1031), (52, .union 1318 97),
  (113, .union 1320 97), (52, .union 1322 97), (52, .union 1324 97), (46, .union 1345 97), (23, .union 1346 97),
  (109, .union 1348 97), (46, .union 1350 97), (109, .union 1352 97), (46, .union 1354 97), (46, .union 1356 97),
  (83, .union 1539 97), (67, .union 1539 1100), (70, .union 1541 46), (98, .union 1541 97), (231, .union 1542 97),
  (119, .union 1543 97), (169, .union 1545 97), (231, .union 1546 97), (119, .union 1547 97), (231, .union 1548 97),
  (119, .union 1549 97), (196, .union 1550 97), (42, .union 1551 97), (51, .union 1569 97), (113, .union 1570 97),
  (98, .union 1572 97), (3, .union 1572 118), (13, .union 1572 525), (52, .union 1574 97), (27, .union 1576 97),
  (54, .union 1576 523), (32, .union 1576 1038), (52, .union 1578 97), (52, .union 1580 97), (46, .union 1601 97),
  (109, .union 1602 97), (109, .union 1604 97), (46, .union 1606 97), (109, .union 1608 97), (46, .union 1610 97),
  (46, .union 1612 97), (225, .union 1792 97), (82, .union 1793 97), (68, .union 1793 100), (213, .union 1794 97),
  (97, .union 1795 97), (213, .union 1796 97), (97, .union 1797 97), (174, .union 1798 97), (213, .union 1800 97),
  (97, .union 1801 97), (174, .union 1802 97), (174, .union 1804 97), (106, .union 1806 97), (44, .union 1824 267),
  (51, .union 1824 1031), (29, .union 1826 97), (29, .union 1828 97), (29, .union 1832 97), (23, .union 1856 97),
  (65, .union 1856 104), (3, .union 1856 122), (24, .union 1858 97), (24, .union 1860 97), (24, .union 1864 97),
  (207, .union 1920 97), (68, .union 1920 98), (83, .union 1921 97), (4, .union 1921 1068), (86, .union 1921 1346),
  (249, .union 1922 97), (106, .union 1923 97), (249, .union 1924 97), (106, .union 1925 97), (196, .union 1926 97),
  (249, .union 1928 97), (106, .union 1929 97), (196, .union 1930 97), (196, .union 1932 97), (39, .union 1952 1066),
  (66, .union 1952 1120), (26, .union 1954 556), (26, .union 1956 556), (26, .union 1960 1289), (100, .union 1984 97),
  (19, .union 1986 1539), (3, .union 1988 124), (17, .union 1988 1098), (19, .union 1992 1031), (1100, .known 2047),
  (709, .known 2046), (855, .known 2045), (855, .known 2043), (855, .known 2039), (1000, .known 2031),
  (1000, .known 1919), (101, .fixed 289 false), (149, .fixed 290 false), (149, .fixed 292 false), (149, .fixed 296 false),
  (97, .fixed 321 false), (146, .fixed 322 false), (146, .fixed 324 false), (146, .fixed 328 false), (101, .fixed 545 false),
  (149, .fixed 546 false), (149, .fixed 548 false), (149, .fixed 552 false), (97, .fixed 577 false), (146, .fixed 578 false),
  (146, .fixed 580 false), (146, .fixed 584 false), (113, .fixed 1057 false), (162, .fixed 1058 false), (162, .fixed 1060 false),
  (162, .fixed 1064 false), (110, .fixed 1089 false), (158, .fixed 1090 false), (158, .fixed 1092 false), (158, .fixed 1096 false),
  (192, .fixed 259 false), (192, .fixed 261 false), (241, .fixed 262 false), (192, .fixed 265 false), (241, .fixed 266 false),
  (241, .fixed 268 false), (192, .fixed 515 false), (192, .fixed 517 false), (241, .fixed 518 false), (192, .fixed 521 false),
  (241, .fixed 522 false), (241, .fixed 524 false), (205, .fixed 1027 false), (205, .fixed 1029 false), (253, .fixed 1030 false),
  (205, .fixed 1033 false), (253, .fixed 1034 false), (253, .fixed 1036 false), (115, .fixed 35 false), (115, .fixed 37 false),
  (163, .fixed 38 false), (115, .fixed 41 false), (163, .fixed 42 false), (163, .fixed 44 false), (111, .fixed 67 false),
  (111, .fixed 69 false), (160, .fixed 70 false), (111, .fixed 73 false), (160, .fixed 74 false), (160, .fixed 76 false),
  (178, .fixed 769 false), (227, .fixed 770 false), (227, .fixed 772 false), (227, .fixed 776 false), (191, .fixed 1281 false),
  (239, .fixed 1282 false), (239, .fixed 1284 false), (239, .fixed 1288 false), (191, .fixed 1537 false), (239, .fixed 1538 false),
  (239, .fixed 1540 false), (239, .fixed 1544 false), (135, .fixed 800 false), (132, .fixed 832 false), (148, .fixed 1312 false),
  (144, .fixed 1344 false), (148, .fixed 1568 false), (144, .fixed 1600 false), (206, .fixed 7 false), (206, .fixed 11 false),
  (206, .fixed 13 false), (255, .fixed 14 false), (17840, .fixed 97 true)]

def sixTree18Node18 : ShapeUnsat 11 sixTree18Shape sixTree18Fix18 :=
  .leaf sixTree18Combo18 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix18
    sixTree18Combo18 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node18

end UnionClosedBoundary.FiniteMask
