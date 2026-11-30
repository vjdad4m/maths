import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo7 : ShapeLPCombo 11 := [
  (88, .score 0), (87, .score 1), (88, .score 2), (88, .score 3), (87, .score 4),
  (160, .score 7), (158, .score 8), (123, .score 9), (122, .score 10), (439, .union 135 30),
  (326, .union 147 142), (851, .union 263 150), (129, .union 263 153), (884, .union 267 147), (230, .union 267 263),
  (326, .union 269 139), (871, .union 269 142), (132, .union 270 139), (365, .union 270 141), (713, .union 270 153),
  (160, .union 275 139), (383, .union 275 143), (427, .union 275 149), (253, .union 275 156), (352, .union 277 15),
  (398, .union 277 151), (383, .union 277 157), (396, .union 278 29), (168, .union 281 154), (945, .union 281 156),
  (97, .union 281 267), (758, .union 282 135), (464, .union 282 139), (843, .union 284 29), (71, .union 284 149),
  (296, .union 284 153), (60, .union 645 153), (812, .union 645 154), (359, .union 650 150), (594, .union 657 278),
  (225, .union 658 387), (60, .union 660 27), (532, .union 771 15), (365, .union 771 401), (441, .union 774 27),
  (115, .union 774 139), (85, .union 774 652), (652, .union 777 30), (535, .union 778 646), (233, .union 780 278),
  (554, .union 780 389), (620, .union 785 660), (433, .union 786 31), (463, .union 786 396), (126, .union 788 30),
  (567, .union 788 404), (204, .union 788 660), (220, .union 792 774), (398, .union 896 155), (398, .union 896 158),
  (628, .union 896 271), (414, .union 896 279), (510, .union 896 283), (1241, .union 896 285), (414, .union 896 286),
  (567, .union 896 390), (554, .union 896 393), (567, .union 896 394), (1527, .union 896 519), (1527, .union 896 523),
  (1515, .union 896 525), (1527, .union 896 526), (786, .union 896 527), (1540, .union 896 531), (1527, .union 896 533),
  (1540, .union 896 534), (801, .union 896 535), (1527, .union 896 537), (1540, .union 896 538), (801, .union 896 539),
  (1527, .union 896 540), (786, .union 896 541), (801, .union 896 542), (771, .union 896 643), (204, .union 896 646),
  (786, .union 896 652), (786, .union 896 773), (232, .union 896 777), (204, .union 896 778), (144, .union 897 15),
  (97, .union 897 780), (253, .union 898 15), (241, .union 900 29), (241, .union 904 27), (253, .union 912 15),
  (1540, .union 1031 896), (1540, .union 1035 896), (1527, .union 1037 896), (1540, .union 1038 896), (801, .union 1039 896),
  (1552, .union 1043 896), (576, .union 1045 658), (250, .union 1045 664), (250, .union 1046 387), (98, .union 1046 773),
  (817, .union 1047 896), (63, .union 1049 408), (271, .union 1049 1046), (93, .union 1050 387), (136, .union 1050 1046),
  (817, .union 1051 896), (158, .union 1052 778), (525, .union 1053 650), (276, .union 1053 785), (953, .union 1054 896),
  (751, .union 1155 31), (145, .union 1155 646), (820, .union 1158 141), (77, .union 1158 277), (699, .union 1162 149),
  (858, .union 1164 27), (474, .union 1169 30), (871, .union 1172 649), (713, .union 1176 1045), (162, .union 1283 30),
  (748, .union 1283 1052), (897, .union 1285 1050), (909, .union 1286 1049), (869, .union 1289 1170), (25, .union 1289 1172),
  (3, .union 1289 1176), (909, .union 1297 896), (922, .union 1298 896), (909, .union 1300 896), (909, .union 1304 896),
  (60, .union 1408 896), (755, .union 1408 1290), (253, .union 1409 29), (266, .union 1410 896), (253, .union 1412 896),
  (253, .union 1416 27), (266, .union 1424 664), (1226, .union 1539 896), (579, .union 1541 402), (634, .union 1541 1052),
  (503, .union 1542 408), (677, .union 1542 792), (46, .union 1542 1302), (197, .union 1543 1162), (798, .union 1545 1046),
  (195, .union 1545 1050), (221, .union 1545 1543), (296, .union 1546 1049), (884, .union 1546 1157), (46, .union 1546 1306),
  (13, .union 1547 786), (107, .union 1548 29), (202, .union 1548 401), (422, .union 1548 1169), (31, .union 1548 1171),
  (46, .union 1548 1299), (405, .union 1548 1547), (418, .union 1550 23), (233, .union 1553 1050), (884, .union 1553 1161),
  (110, .union 1553 1408), (1239, .union 1554 896), (306, .union 1555 15), (91, .union 1555 396), (36, .union 1555 774),
  (1226, .union 1556 896), (418, .union 1557 23), (305, .union 1558 23), (1226, .union 1560 896), (292, .union 1561 23),
  (418, .union 1564 23), (96, .union 1664 658), (368, .union 1664 664), (26, .union 1664 1164), (154, .union 1664 1290),
  (529, .union 1664 1292), (571, .union 1665 896), (583, .union 1666 896), (571, .union 1668 896), (571, .union 1672 896),
  (543, .union 1680 896), (41, .union 1680 1170), (230, .union 1792 154), (113, .union 1792 643), (290, .union 1792 657),
  (180, .union 1792 1176), (368, .union 1792 1292), (583, .union 1793 896), (596, .union 1794 896), (583, .union 1796 896),
  (583, .union 1800 896), (596, .union 1808 896), (126, .union 1922 1561), (180, .union 1922 1562), (253, .union 1924 1562),
  (11000, .known 2047), (8150, .known 2046), (8179, .known 2045), (8150, .known 2043), (8150, .known 2039),
  (8179, .known 2031), (1659, .fixed 131 false), (1649, .fixed 133 false), (1659, .fixed 134 false), (1649, .fixed 137 false),
  (1659, .fixed 138 false), (1649, .fixed 140 false), (1659, .fixed 145 false), (1669, .fixed 146 false), (1659, .fixed 148 false),
  (1659, .fixed 152 false), (1669, .fixed 259 false), (1659, .fixed 261 false), (1669, .fixed 262 false), (1659, .fixed 265 false),
  (1669, .fixed 266 false), (1659, .fixed 268 false), (1669, .fixed 273 false), (1679, .fixed 274 false), (1669, .fixed 276 false),
  (1669, .fixed 280 false), (1916, .fixed 515 false), (1906, .fixed 517 false), (1916, .fixed 518 false), (1906, .fixed 521 false),
  (1916, .fixed 522 false), (1906, .fixed 524 false), (1916, .fixed 529 false), (1925, .fixed 530 false), (1916, .fixed 532 false),
  (1916, .fixed 536 false), (1925, .fixed 1027 false), (1916, .fixed 1029 false), (1925, .fixed 1030 false), (1916, .fixed 1033 false),
  (1925, .fixed 1034 false), (1916, .fixed 1036 false), (1925, .fixed 1041 false), (1935, .fixed 1042 false), (1925, .fixed 1044 false),
  (1925, .fixed 1048 false), (1159, .fixed 385 false), (1169, .fixed 386 false), (1159, .fixed 388 false), (1159, .fixed 392 false),
  (1169, .fixed 400 false), (1406, .fixed 641 false), (1415, .fixed 642 false), (1406, .fixed 644 false), (1406, .fixed 648 false),
  (1415, .fixed 656 false), (1415, .fixed 769 false), (1425, .fixed 770 false), (1415, .fixed 772 false), (1415, .fixed 776 false),
  (1425, .fixed 784 false), (1415, .fixed 1153 false), (1425, .fixed 1154 false), (1415, .fixed 1156 false), (1415, .fixed 1160 false),
  (1425, .fixed 1168 false), (1425, .fixed 1281 false), (1435, .fixed 1282 false), (1425, .fixed 1284 false), (1425, .fixed 1288 false),
  (1435, .fixed 1296 false), (1672, .fixed 1537 false), (1682, .fixed 1538 false), (1672, .fixed 1540 false), (1672, .fixed 1544 false),
  (1682, .fixed 1552 false), (2159, .fixed 7 false), (2159, .fixed 11 false), (2150, .fixed 13 false), (2159, .fixed 14 false),
  (2169, .fixed 19 false), (2159, .fixed 21 false), (2169, .fixed 22 false), (2159, .fixed 25 false), (2169, .fixed 26 false),
  (2159, .fixed 28 false), (53042, .fixed 896 true)]

def fiveTree6Node7 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix7 :=
  .leaf fiveTree6Combo7 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix7
    fiveTree6Combo7 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node7

end UnionClosedBoundary.FiniteMask
