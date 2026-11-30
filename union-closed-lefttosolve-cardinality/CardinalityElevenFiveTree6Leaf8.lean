import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo8 : ShapeLPCombo 11 := [
  (156, .score 0), (151, .score 1), (156, .score 2), (97, .score 3), (93, .score 4),
  (102, .score 7), (102, .score 8), (93, .score 9), (50, .score 10), (107, .union 19 14),
  (487, .union 29 7), (528, .union 30 7), (442, .union 139 7), (401, .union 141 7), (442, .union 142 7),
  (483, .union 147 7), (590, .union 153 19), (442, .union 267 7), (401, .union 269 7), (442, .union 270 7),
  (483, .union 275 7), (442, .union 277 7), (311, .union 278 7), (172, .union 278 14), (833, .union 281 7),
  (1011, .union 282 7), (970, .union 284 7), (210, .union 523 7), (487, .union 525 7), (528, .union 526 7),
  (45, .union 527 281), (33, .union 531 7), (67, .union 531 408), (528, .union 533 7), (569, .union 534 7),
  (1043, .union 537 7), (13, .union 537 21), (591, .union 538 7), (485, .union 538 11), (21, .union 538 22),
  (1056, .union 540 7), (311, .union 643 7), (172, .union 643 28), (442, .union 645 7), (483, .union 646 7),
  (970, .union 649 7), (1011, .union 650 7), (833, .union 652 7), (1011, .union 657 7), (734, .union 658 7),
  (100, .union 658 408), (1011, .union 660 7), (1539, .union 664 7), (483, .union 771 7), (270, .union 773 7),
  (172, .union 773 21), (483, .union 774 7), (970, .union 777 7), (874, .union 778 7), (970, .union 780 7),
  (1011, .union 785 7), (1051, .union 786 7), (693, .union 788 7), (1539, .union 792 7), (1914, .union 896 7),
  (7, .union 896 389), (647, .union 897 28), (965, .union 898 7), (494, .union 900 21), (50, .union 900 652),
  (1453, .union 904 7), (1493, .union 912 7), (50, .union 914 7), (381, .union 1031 900), (714, .union 1037 7),
  (19, .union 1038 22), (349, .union 1043 389), (397, .union 1043 390), (111, .union 1043 523), (19, .union 1043 1035),
  (825, .union 1045 394), (755, .union 1046 7), (194, .union 1046 387), (91, .union 1047 281), (702, .union 1049 7),
  (532, .union 1049 408), (602, .union 1050 404), (87, .union 1050 652), (1437, .union 1052 7), (323, .union 1155 404),
  (823, .union 1157 154), (769, .union 1158 7), (95, .union 1158 14), (1351, .union 1161 7), (912, .union 1162 7),
  (480, .union 1162 22), (426, .union 1164 149), (380, .union 1164 153), (264, .union 1169 7), (821, .union 1169 396),
  (549, .union 1170 7), (884, .union 1170 393), (1392, .union 1172 7), (1920, .union 1176 7), (762, .union 1283 28),
  (63, .union 1283 396), (39, .union 1283 1049), (769, .union 1285 7), (54, .union 1285 13), (292, .union 1286 25),
  (100, .union 1286 394), (893, .union 1289 7), (215, .union 1289 26), (243, .union 1289 531), (1370, .union 1290 7),
  (120, .union 1292 13), (428, .union 1292 21), (803, .union 1292 156), (1158, .union 1297 7), (64, .union 1297 21),
  (95, .union 1297 1038), (74, .union 1297 1043), (654, .union 1298 11), (572, .union 1298 13), (206, .union 1298 523),
  (1046, .union 1300 7), (345, .union 1300 1035), (1920, .union 1304 7), (2217, .union 1408 7), (111, .union 1409 7),
  (505, .union 1409 19), (460, .union 1409 1038), (528, .union 1410 27), (84, .union 1410 1045), (66, .union 1410 1155),
  (229, .union 1412 1409), (1834, .union 1416 7), (166, .union 1417 13), (466, .union 1418 408), (1874, .union 1424 7),
  (466, .union 1425 1286), (21, .union 1426 1290), (466, .union 1428 7), (1111, .union 1432 7), (53, .union 1539 408),
  (278, .union 1539 897), (545, .union 1539 1164), (909, .union 1541 402), (218, .union 1542 658), (137, .union 1542 778),
  (271, .union 1542 1169), (250, .union 1542 1417), (1437, .union 1545 7), (925, .union 1546 401), (236, .union 1546 408),
  (318, .union 1546 788), (702, .union 1548 7), (164, .union 1548 1049), (571, .union 1548 1306), (401, .union 1553 1155),
  (1077, .union 1553 1412), (726, .union 1554 7), (16, .union 1554 149), (166, .union 1554 156), (334, .union 1554 1038),
  (277, .union 1554 1410), (31, .union 1555 11), (1323, .union 1556 7), (154, .union 1556 1037), (31, .union 1558 7),
  (2006, .union 1560 7), (626, .union 1561 7), (676, .union 1562 7), (626, .union 1564 7), (2204, .union 1664 7),
  (6, .union 1664 26), (74, .union 1664 1542), (789, .union 1665 1050), (74, .union 1665 1155), (797, .union 1666 14),
  (188, .union 1666 154), (56, .union 1666 402), (392, .union 1666 1410), (227, .union 1668 13), (682, .union 1668 22),
  (483, .union 1668 150), (1920, .union 1672 7), (521, .union 1673 7), (571, .union 1674 7), (521, .union 1676 7),
  (1960, .union 1680 7), (571, .union 1681 7), (621, .union 1682 7), (571, .union 1684 7), (1216, .union 1688 7),
  (2204, .union 1792 7), (6, .union 1792 1286), (74, .union 1792 1539), (1392, .union 1793 26), (1288, .union 1794 25),
  (144, .union 1794 387), (58, .union 1796 387), (225, .union 1796 531), (545, .union 1796 1035), (36, .union 1796 1169),
  (528, .union 1796 1665), (1920, .union 1800 7), (521, .union 1801 7), (571, .union 1802 7), (521, .union 1804 7),
  (1960, .union 1808 7), (571, .union 1809 7), (621, .union 1810 7), (571, .union 1812 7), (1216, .union 1816 7),
  (1874, .union 1920 7), (466, .union 1921 7), (908, .union 1922 7), (466, .union 1924 7), (1111, .union 1928 7),
  (1161, .union 1936 7), (2485, .union 2016 7), (521, .union 2018 7), (494, .union 2032 1426), (453, .union 2032 2017),
  (453, .union 2032 2020), (11000, .known 2047), (6728, .known 2046), (6823, .known 2045), (6728, .known 2043),
  (7960, .known 2039), (8055, .known 2031), (1135, .fixed 131 false), (1103, .fixed 133 false), (1135, .fixed 134 false),
  (1514, .fixed 137 false), (1546, .fixed 138 false), (1514, .fixed 140 false), (1546, .fixed 145 false), (1577, .fixed 146 false),
  (1546, .fixed 148 false), (1956, .fixed 152 false), (1135, .fixed 259 false), (1103, .fixed 261 false), (1135, .fixed 262 false),
  (1514, .fixed 265 false), (1546, .fixed 266 false), (1514, .fixed 268 false), (1546, .fixed 273 false), (1577, .fixed 274 false),
  (1546, .fixed 276 false), (1956, .fixed 280 false), (1202, .fixed 515 false), (1170, .fixed 517 false), (1202, .fixed 518 false),
  (1581, .fixed 521 false), (1612, .fixed 522 false), (1581, .fixed 524 false), (1612, .fixed 529 false), (1644, .fixed 530 false),
  (1612, .fixed 532 false), (2023, .fixed 536 false), (1498, .fixed 1027 false), (1467, .fixed 1029 false), (1498, .fixed 1030 false),
  (1877, .fixed 1033 false), (1909, .fixed 1034 false), (1877, .fixed 1036 false), (1909, .fixed 1041 false), (1941, .fixed 1042 false),
  (1909, .fixed 1044 false), (2320, .fixed 1048 false), (1479, .fixed 385 false), (1510, .fixed 386 false), (1479, .fixed 388 false),
  (1889, .fixed 392 false), (1921, .fixed 400 false), (1546, .fixed 641 false), (1577, .fixed 642 false), (1546, .fixed 644 false),
  (1956, .fixed 648 false), (1988, .fixed 656 false), (1546, .fixed 769 false), (1577, .fixed 770 false), (1546, .fixed 772 false),
  (1956, .fixed 776 false), (1988, .fixed 784 false), (1842, .fixed 1153 false), (1874, .fixed 1154 false), (1842, .fixed 1156 false),
  (2253, .fixed 1160 false), (2284, .fixed 1168 false), (1842, .fixed 1281 false), (1874, .fixed 1282 false), (1842, .fixed 1284 false),
  (2253, .fixed 1288 false), (2284, .fixed 1296 false), (1909, .fixed 1537 false), (1941, .fixed 1538 false), (1909, .fixed 1540 false),
  (2320, .fixed 1544 false), (2351, .fixed 1552 false), (98996, .fixed 7 true)]

def fiveTree6Node8 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix8 :=
  .leaf fiveTree6Combo8 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix8
    fiveTree6Combo8 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node8

end UnionClosedBoundary.FiniteMask
