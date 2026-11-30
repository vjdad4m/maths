import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo14 : ShapeLPCombo 11 := [
  (118, .score 0), (118, .score 1), (80, .score 2), (78, .score 3), (172, .score 5),
  (124, .score 6), (129, .score 8), (97, .score 9), (84, .score 10), (122, .union 106 71),
  (729, .union 108 15), (64, .union 108 71), (721, .union 113 15), (549, .union 113 102), (445, .union 116 106),
  (252, .union 263 71), (621, .union 263 77), (123, .union 263 101), (236, .union 267 75), (777, .union 267 77),
  (38, .union 269 45), (13, .union 269 71), (426, .union 269 101), (116, .union 269 108), (363, .union 269 114),
  (399, .union 269 120), (207, .union 270 99), (567, .union 270 105), (582, .union 270 116), (246, .union 271 114),
  (560, .union 291 118), (581, .union 291 121), (1000, .union 291 124), (167, .union 293 78), (601, .union 323 291),
  (944, .union 325 291), (944, .union 326 291), (961, .union 329 291), (961, .union 330 291), (1303, .union 332 291),
  (183, .union 333 122), (183, .union 334 291), (112, .union 353 291), (112, .union 354 291), (455, .union 356 291),
  (472, .union 360 291), (1176, .union 368 291), (26, .union 369 291), (26, .union 370 291), (466, .union 376 291),
  (1283, .union 519 291), (1300, .union 523 291), (1643, .union 525 291), (1643, .union 526 291), (597, .union 527 291),
  (452, .union 547 291), (64, .union 549 291), (731, .union 549 300), (794, .union 550 291), (287, .union 553 293),
  (524, .union 553 297), (812, .union 554 291), (19, .union 579 46), (72, .union 579 78), (1231, .union 581 120),
  (601, .union 582 39), (294, .union 582 43), (336, .union 582 75), (325, .union 585 43), (923, .union 585 45),
  (588, .union 586 71), (661, .union 586 114), (942, .union 588 46), (469, .union 590 298), (400, .union 609 78),
  (760, .union 616 78), (298, .union 624 79), (94, .union 626 583), (65, .union 628 590), (142, .union 774 115),
  (560, .union 774 117), (42, .union 775 624), (399, .union 777 122), (145, .union 777 291), (216, .union 777 628),
  (445, .union 777 632), (104, .union 782 624), (378, .union 782 625), (357, .union 801 291), (164, .union 802 291),
  (193, .union 802 294), (142, .union 804 291), (314, .union 804 294), (244, .union 804 632), (343, .union 808 372),
  (374, .union 808 579), (824, .union 1031 780), (43, .union 1031 781), (602, .union 1035 833), (63, .union 1037 779),
  (356, .union 1037 834), (1085, .union 1037 836), (181, .union 1038 771), (683, .union 1038 840), (305, .union 1038 864),
  (250, .union 1059 1031), (253, .union 1059 1037), (439, .union 1062 781), (50, .union 1062 1061), (278, .union 1066 1035),
  (441, .union 1068 1035), (487, .union 1093 774), (480, .union 1093 1068), (551, .union 1097 778), (471, .union 1097 840),
  (342, .union 1097 1065), (724, .union 1098 780), (472, .union 1100 778), (585, .union 1100 1065), (648, .union 1100 1066),
  (674, .union 1102 291), (94, .union 1122 1035), (379, .union 1122 1093), (665, .union 1124 771), (192, .union 1124 833),
  (404, .union 1128 628), (470, .union 1128 1101), (1578, .union 1136 291), (518, .union 1137 291), (518, .union 1138 291),
  (937, .union 1140 291), (958, .union 1144 291), (833, .union 1283 291), (128, .union 1283 632), (1303, .union 1285 291),
  (399, .union 1286 556), (183, .union 1287 778), (755, .union 1289 556), (146, .union 1289 1094), (1189, .union 1290 773),
  (132, .union 1290 1121), (204, .union 1291 1101), (1663, .union 1292 291), (622, .union 1293 291), (622, .union 1294 291),
  (53, .union 1313 293), (136, .union 1313 300), (284, .union 1313 626), (462, .union 1316 1098), (738, .union 1320 1039),
  (94, .union 1320 1286), (588, .union 1345 1038), (438, .union 1348 834), (51, .union 1348 836), (42, .union 1349 1122),
  (21, .union 1352 1068), (140, .union 1353 1346), (420, .union 1376 1289), (213, .union 1392 1286), (140, .union 1392 1354),
  (1248, .union 1539 1352), (586, .union 1541 116), (64, .union 1541 1059), (63, .union 1541 1061), (327, .union 1541 1068),
  (769, .union 1542 1346), (534, .union 1543 291), (1200, .union 1545 1094), (352, .union 1545 1316), (525, .union 1546 1286),
  (321, .union 1546 1345), (762, .union 1546 1348), (483, .union 1547 75), (72, .union 1547 1286), (475, .union 1548 1061),
  (1003, .union 1548 1091), (472, .union 1548 1314), (421, .union 1549 1062), (77, .union 1549 1349), (321, .union 1550 1061),
  (177, .union 1550 1098), (476, .union 1550 1549), (49, .union 1569 1392), (711, .union 1569 1542), (649, .union 1570 588),
  (111, .union 1570 628), (1102, .union 1572 291), (1119, .union 1576 291), (376, .union 1580 291), (1196, .union 1601 291),
  (1196, .union 1602 291), (52, .union 1603 1356), (1539, .union 1604 291), (470, .union 1605 291), (470, .union 1606 291),
  (262, .union 1608 880), (281, .union 1608 1031), (382, .union 1608 1121), (551, .union 1608 1541), (24, .union 1608 1542),
  (56, .union 1608 1545), (547, .union 1609 291), (467, .union 1610 291), (25, .union 1610 1324), (910, .union 1612 291),
  (708, .union 1632 291), (754, .union 1648 291), (1154, .union 1793 291), (1154, .union 1794 291), (1496, .union 1796 291),
  (419, .union 1797 291), (419, .union 1798 291), (1514, .union 1800 291), (440, .union 1801 291), (440, .union 1802 291),
  (140, .union 1804 1069), (140, .union 1804 1070), (234, .union 1804 1095), (256, .union 1804 1099), (87, .union 1804 1542),
  (24, .union 1824 291), (102, .union 1824 372), (424, .union 1824 579), (115, .union 1824 587), (1102, .union 1856 291),
  (406, .union 1860 1356), (376, .union 1864 291), (2003, .union 1920 291), (55, .union 1920 298), (159, .union 1920 624),
  (766, .union 1921 291), (534, .union 1921 589), (400, .union 1922 610), (742, .union 1922 612), (157, .union 1922 624),
  (1718, .union 1924 291), (404, .union 1925 291), (404, .union 1926 291), (1739, .union 1928 291), (429, .union 1929 291),
  (429, .union 1930 291), (923, .union 1932 291), (702, .union 1952 624), (1236, .union 1984 291), (329, .union 1988 291),
  (354, .union 1992 291), (11000, .known 2047), (7519, .known 2046), (7519, .known 2045), (8318, .known 2043),
  (8359, .known 2039), (10000, .known 2031), (10000, .known 1919), (1066, .fixed 289 false), (1066, .fixed 290 false),
  (1332, .fixed 292 false), (1346, .fixed 296 false), (1406, .fixed 321 false), (1406, .fixed 322 false), (1672, .fixed 324 false),
  (1685, .fixed 328 false), (1289, .fixed 545 false), (1289, .fixed 546 false), (1556, .fixed 548 false), (1569, .fixed 552 false),
  (1629, .fixed 577 false), (1629, .fixed 578 false), (1895, .fixed 580 false), (1909, .fixed 584 false), (1379, .fixed 1057 false),
  (1379, .fixed 1058 false), (1645, .fixed 1060 false), (1659, .fixed 1064 false), (1718, .fixed 1089 false), (1718, .fixed 1090 false),
  (1985, .fixed 1092 false), (1998, .fixed 1096 false), (1446, .fixed 259 false), (1712, .fixed 261 false), (1712, .fixed 262 false),
  (1726, .fixed 265 false), (1726, .fixed 266 false), (1992, .fixed 268 false), (1669, .fixed 515 false), (1936, .fixed 517 false),
  (1936, .fixed 518 false), (1949, .fixed 521 false), (1949, .fixed 522 false), (2216, .fixed 524 false), (1759, .fixed 1027 false),
  (2025, .fixed 1029 false), (2025, .fixed 1030 false), (2039, .fixed 1033 false), (2039, .fixed 1034 false), (2305, .fixed 1036 false),
  (1139, .fixed 35 false), (1406, .fixed 37 false), (1406, .fixed 38 false), (1419, .fixed 41 false), (1419, .fixed 42 false),
  (1685, .fixed 44 false), (1479, .fixed 67 false), (1745, .fixed 69 false), (1745, .fixed 70 false), (1759, .fixed 73 false),
  (1759, .fixed 74 false), (2025, .fixed 76 false), (1596, .fixed 769 false), (1596, .fixed 770 false), (1862, .fixed 772 false),
  (1876, .fixed 776 false), (1685, .fixed 1281 false), (1685, .fixed 1282 false), (1952, .fixed 1284 false), (1965, .fixed 1288 false),
  (1909, .fixed 1537 false), (1909, .fixed 1538 false), (2175, .fixed 1540 false), (2189, .fixed 1544 false), (1216, .fixed 800 false),
  (1556, .fixed 832 false), (1305, .fixed 1312 false), (1645, .fixed 1344 false), (1529, .fixed 1568 false), (1869, .fixed 1600 false),
  (1786, .fixed 7 false), (1799, .fixed 11 false), (2066, .fixed 13 false), (2066, .fixed 14 false), (1099, .fixed 97 false),
  (1099, .fixed 98 false), (1365, .fixed 100 false), (1379, .fixed 104 false), (1025, .fixed 352 false), (1249, .fixed 608 false),
  (1338, .fixed 1120 false), (1926, .fixed 112 false), (1836, .fixed 1792 false), (61004, .fixed 291 true)]

def sixTree18Node14 : ShapeUnsat 11 sixTree18Shape sixTree18Fix14 :=
  .leaf sixTree18Combo14 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix14
    sixTree18Combo14 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node14

end UnionClosedBoundary.FiniteMask
