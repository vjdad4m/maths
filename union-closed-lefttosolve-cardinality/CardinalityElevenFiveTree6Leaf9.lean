import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo9 : ShapeLPCombo 11 := [
  (162, .score 0), (70, .score 1), (55, .score 2), (55, .score 3), (43, .score 4),
  (230, .score 7), (210, .score 8), (90, .score 9), (86, .score 10), (289, .union 135 14),
  (62, .union 135 25), (177, .union 139 28), (202, .union 141 22), (99, .union 142 21), (1214, .union 142 28),
  (456, .union 147 28), (174, .union 153 139), (783, .union 156 22), (256, .union 263 21), (119, .union 267 149),
  (413, .union 267 153), (201, .union 269 22), (461, .union 269 25), (292, .union 270 15), (219, .union 270 29),
  (279, .union 270 141), (704, .union 270 154), (637, .union 275 21), (315, .union 277 14), (177, .union 277 150),
  (275, .union 277 263), (1229, .union 278 19), (371, .union 278 149), (767, .union 281 156), (911, .union 282 150),
  (684, .union 282 154), (1369, .union 284 29), (1990, .union 385 7), (1990, .union 385 11), (1831, .union 385 13),
  (14, .union 385 155), (3015, .union 385 158), (224, .union 385 271), (2458, .union 385 279), (61, .union 385 283),
  (2051, .union 385 285), (1239, .union 385 286), (27, .union 402 385), (189, .union 519 26), (1423, .union 519 385),
  (1612, .union 523 385), (1602, .union 525 26), (108, .union 525 150), (2576, .union 526 385), (1254, .union 527 385),
  (1718, .union 531 385), (1848, .union 533 385), (616, .union 534 30), (2065, .union 534 385), (1331, .union 535 385),
  (52, .union 535 396), (1848, .union 537 385), (2681, .union 538 385), (1383, .union 539 385), (471, .union 540 14),
  (2341, .union 540 385), (1542, .union 541 385), (3647, .union 542 385), (2619, .union 543 385), (629, .union 641 14),
  (362, .union 642 21), (915, .union 642 385), (39, .union 643 385), (362, .union 644 284), (619, .union 644 400),
  (170, .union 645 385), (1002, .union 646 385), (685, .union 648 21), (693, .union 648 385), (170, .union 649 150),
  (289, .union 650 27), (54, .union 650 150), (1133, .union 652 385), (508, .union 654 385), (264, .union 656 13),
  (540, .union 656 19), (380, .union 656 25), (5, .union 656 282), (238, .union 656 385), (33, .union 656 525),
  (275, .union 657 28), (1108, .union 658 385), (637, .union 662 385), (111, .union 666 21), (369, .union 666 31),
  (158, .union 666 408), (7, .union 668 31), (790, .union 668 385), (769, .union 769 14), (1417, .union 770 385),
  (220, .union 771 28), (1518, .union 772 385), (351, .union 773 385), (1183, .union 774 385), (1518, .union 776 385),
  (351, .union 777 30), (1183, .union 778 385), (1314, .union 780 385), (729, .union 782 385), (1601, .union 784 385),
  (212, .union 785 30), (244, .union 785 385), (233, .union 786 29), (630, .union 786 385), (426, .union 786 664),
  (1419, .union 788 385), (858, .union 790 385), (1419, .union 792 385), (31, .union 794 154), (827, .union 794 385),
  (158, .union 796 15), (533, .union 796 27), (254, .union 796 660), (1649, .union 1031 385), (1649, .union 1035 385),
  (1780, .union 1037 385), (2613, .union 1038 385), (235, .union 1039 30), (1064, .union 1039 385), (1755, .union 1043 385),
  (1771, .union 1045 385), (2718, .union 1046 385), (1428, .union 1047 385), (1886, .union 1049 385), (2718, .union 1050 385),
  (1428, .union 1051 385), (430, .union 1052 30), (2419, .union 1052 385), (1129, .union 1053 385), (458, .union 1053 664),
  (3035, .union 1054 385), (1116, .union 1055 385), (270, .union 1153 14), (387, .union 1153 385), (1305, .union 1154 385),
  (207, .union 1157 385), (1040, .union 1158 385), (1407, .union 1160 385), (1040, .union 1162 385), (1170, .union 1164 27),
  (554, .union 1166 385), (1489, .union 1168 385), (128, .union 1169 25), (184, .union 1169 31), (824, .union 1170 31),
  (322, .union 1170 385), (1031, .union 1172 25), (100, .union 1172 385), (72, .union 1172 650), (72, .union 1172 796),
  (683, .union 1174 385), (261, .union 1176 660), (207, .union 1176 1161), (683, .union 1178 385), (172, .union 1180 29),
  (83, .union 1180 386), (587, .union 1180 650), (798, .union 1281 385), (1020, .union 1282 385), (353, .union 1282 386),
  (73, .union 1282 644), (54, .union 1283 28), (1547, .union 1284 385), (388, .union 1285 30), (866, .union 1286 385),
  (355, .union 1286 664), (306, .union 1288 19), (167, .union 1288 29), (537, .union 1288 388), (537, .union 1288 392),
  (114, .union 1289 25), (274, .union 1289 660), (355, .union 1290 31), (866, .union 1290 385), (1351, .union 1292 385),
  (775, .union 1294 385), (1132, .union 1296 385), (295, .union 1296 896), (203, .union 1296 1283), (493, .union 1297 15),
  (1326, .union 1298 385), (1342, .union 1300 385), (114, .union 1300 1045), (37, .union 1304 27), (1328, .union 1304 385),
  (37, .union 1306 23), (1063, .union 1308 385), (324, .union 1408 644), (759, .union 1416 385), (584, .union 1425 30),
  (1639, .union 1537 22), (2287, .union 1538 385), (1338, .union 1539 385), (2388, .union 1540 385), (177, .union 1541 30),
  (388, .union 1541 385), (904, .union 1541 1302), (2301, .union 1542 385), (919, .union 1543 385), (2388, .union 1544 385),
  (602, .union 1545 385), (867, .union 1545 1306), (2301, .union 1546 385), (919, .union 1547 385), (2432, .union 1548 385),
  (1078, .union 1549 385), (2096, .union 1550 385), (2470, .union 1552 385), (76, .union 1553 1155), (1407, .union 1553 1156),
  (91, .union 1553 1304), (2407, .union 1554 385), (1048, .union 1555 385), (2537, .union 1556 385), (1207, .union 1557 385),
  (2225, .union 1558 385), (2070, .union 1559 385), (2537, .union 1560 385), (1207, .union 1561 385), (2225, .union 1562 385),
  (431, .union 1563 385), (2384, .union 1564 385), (1165, .union 1664 385), (279, .union 1666 15), (450, .union 1666 660),
  (762, .union 1668 26), (97, .union 1668 149), (2, .union 1670 7), (171, .union 1670 23), (701, .union 1672 15),
  (158, .union 1672 404), (2, .union 1674 11), (171, .union 1674 23), (333, .union 1676 23), (82, .union 1680 26),
  (883, .union 1680 385), (302, .union 1682 385), (462, .union 1684 23), (462, .union 1688 23), (1305, .union 1792 385),
  (76, .union 1793 385), (529, .union 1794 28), (380, .union 1794 385), (1040, .union 1796 385), (394, .union 1798 23),
  (189, .union 1800 26), (25, .union 1800 31), (826, .union 1800 385), (394, .union 1802 385), (554, .union 1804 385),
  (27, .union 1808 21), (311, .union 1808 385), (808, .union 1808 1176), (523, .union 1810 385), (683, .union 1812 385),
  (683, .union 1816 385), (11000, .known 2047), (6596, .known 2046), (8539, .known 2045), (8843, .known 2043),
  (8843, .known 2039), (9090, .known 2031), (769, .fixed 131 false), (871, .fixed 133 false), (1518, .fixed 134 false),
  (871, .fixed 137 false), (1518, .fixed 138 false), (1620, .fixed 140 false), (953, .fixed 145 false), (1601, .fixed 146 false),
  (1702, .fixed 148 false), (1702, .fixed 152 false), (910, .fixed 259 false), (1011, .fixed 261 false), (1659, .fixed 262 false),
  (1011, .fixed 265 false), (1659, .fixed 266 false), (1761, .fixed 268 false), (1093, .fixed 273 false), (1741, .fixed 274 false),
  (1843, .fixed 276 false), (1843, .fixed 280 false), (1751, .fixed 515 false), (1852, .fixed 517 false), (2500, .fixed 518 false),
  (1852, .fixed 521 false), (2500, .fixed 522 false), (2601, .fixed 524 false), (1934, .fixed 529 false), (2582, .fixed 530 false),
  (2683, .fixed 532 false), (2683, .fixed 536 false), (1780, .fixed 1027 false), (1881, .fixed 1029 false), (2529, .fixed 1030 false),
  (1881, .fixed 1033 false), (2529, .fixed 1034 false), (2630, .fixed 1036 false), (1963, .fixed 1041 false), (2611, .fixed 1042 false),
  (2712, .fixed 1044 false), (2712, .fixed 1048 false), (175304, .fixed 385 true)]

def fiveTree6Node9 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix9 :=
  .leaf fiveTree6Combo9 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix9
    fiveTree6Combo9 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node9

end UnionClosedBoundary.FiniteMask
