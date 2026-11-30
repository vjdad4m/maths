import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo19 : ShapeLPCombo 11 := [
  (129, .score 0), (129, .score 1), (129, .score 2), (75, .score 3), (129, .score 5),
  (129, .score 6), (111, .score 8), (86, .score 9), (84, .score 10), (494, .union 46 7),
  (821, .union 75 7), (1086, .union 97 7), (494, .union 98 11), (494, .union 100 13), (494, .union 100 14),
  (1671, .union 104 7), (679, .union 105 7), (712, .union 112 7), (675, .union 112 11), (521, .union 112 13),
  (331, .union 115 7), (154, .union 116 45), (331, .union 117 7), (1530, .union 120 7), (335, .union 121 7),
  (923, .union 122 7), (483, .union 263 106), (43, .union 263 112), (362, .union 267 102), (648, .union 267 108),
  (294, .union 269 45), (154, .union 269 99), (562, .union 269 114), (294, .union 270 78), (716, .union 270 114),
  (233, .union 325 46), (612, .union 330 124), (1422, .union 352 7), (526, .union 353 7), (526, .union 354 7),
  (339, .union 356 7), (1010, .union 360 7), (1685, .union 368 7), (531, .union 369 7), (531, .union 370 7),
  (531, .union 372 7), (1123, .union 376 7), (745, .union 519 300), (25, .union 523 75), (243, .union 523 114),
  (642, .union 523 298), (293, .union 523 325), (194, .union 525 294), (1010, .union 525 329), (311, .union 526 124),
  (526, .union 526 293), (368, .union 526 298), (745, .union 547 332), (632, .union 549 7), (113, .union 549 332),
  (640, .union 550 7), (80, .union 550 297), (25, .union 550 526), (408, .union 551 78), (186, .union 551 356),
  (1204, .union 553 7), (25, .union 553 525), (592, .union 554 7), (449, .union 554 291), (25, .union 554 523),
  (119, .union 579 46), (617, .union 581 7), (246, .union 582 112), (362, .union 585 39), (693, .union 585 43),
  (705, .union 586 7), (1091, .union 588 7), (25, .union 588 14), (1593, .union 608 7), (157, .union 609 7),
  (745, .union 612 7), (1230, .union 616 7), (1905, .union 624 7), (800, .union 625 14), (251, .union 626 7),
  (800, .union 628 7), (1392, .union 632 7), (153, .union 773 43), (308, .union 773 77), (1152, .union 777 7),
  (128, .union 777 581), (113, .union 777 588), (58, .union 778 7), (691, .union 778 116), (175, .union 779 7),
  (175, .union 781 7), (175, .union 782 585), (909, .union 801 7), (441, .union 802 7), (468, .union 802 11),
  (909, .union 804 7), (1393, .union 808 7), (441, .union 833 7), (909, .union 834 7), (909, .union 836 7),
  (1393, .union 840 7), (909, .union 864 7), (1000, .union 880 7), (331, .union 1035 771), (526, .union 1037 326),
  (39, .union 1037 551), (417, .union 1037 556), (676, .union 1038 116), (766, .union 1059 7), (139, .union 1061 7),
  (627, .union 1061 780), (766, .union 1062 780), (1093, .union 1065 7), (154, .union 1066 121), (448, .union 1066 773),
  (469, .union 1066 774), (672, .union 1068 7), (578, .union 1068 771), (592, .union 1094 7), (1250, .union 1097 7),
  (515, .union 1100 7), (1609, .union 1120 7), (136, .union 1121 7), (574, .union 1121 1038), (720, .union 1122 7),
  (46, .union 1122 556), (285, .union 1124 1035), (3188, .union 1128 7), (1926, .union 1136 7), (825, .union 1137 7),
  (191, .union 1138 15), (634, .union 1138 1035), (170, .union 1140 7), (655, .union 1140 15), (1417, .union 1144 7),
  (87, .union 1283 78), (331, .union 1283 118), (179, .union 1283 579), (333, .union 1283 610), (930, .union 1285 297),
  (538, .union 1286 77), (392, .union 1286 1098), (314, .union 1289 1063), (766, .union 1289 1091), (174, .union 1289 1094),
  (298, .union 1290 556), (766, .union 1290 1093), (200, .union 1291 7), (1129, .union 1292 7), (285, .union 1292 579),
  (200, .union 1293 7), (200, .union 1294 609), (665, .union 1313 7), (265, .union 1313 300), (930, .union 1314 7),
  (633, .union 1316 7), (21, .union 1316 551), (1414, .union 1320 7), (930, .union 1345 7), (661, .union 1346 7),
  (269, .union 1346 1037), (638, .union 1348 7), (1414, .union 1352 7), (200, .union 1353 1098), (930, .union 1376 7),
  (1025, .union 1392 7), (57, .union 1539 78), (157, .union 1539 1065), (735, .union 1539 1100), (200, .union 1539 1354),
  (476, .union 1541 120), (123, .union 1541 1031), (180, .union 1541 1066), (434, .union 1542 121), (743, .union 1545 7),
  (644, .union 1545 778), (246, .union 1545 1098), (327, .union 1546 79), (481, .union 1546 1124), (292, .union 1546 1348),
  (469, .union 1547 7), (274, .union 1548 774), (468, .union 1548 833), (96, .union 1548 1098), (469, .union 1550 556),
  (354, .union 1569 7), (795, .union 1569 1548), (1000, .union 1570 7), (149, .union 1570 1549), (557, .union 1572 7),
  (397, .union 1572 330), (196, .union 1572 609), (1634, .union 1576 7), (469, .union 1577 7), (469, .union 1578 7),
  (469, .union 1580 7), (762, .union 1601 7), (331, .union 1601 294), (56, .union 1601 1121), (1150, .union 1602 7),
  (175, .union 1604 810), (175, .union 1604 842), (200, .union 1604 1321), (200, .union 1604 1322), (200, .union 1604 1324),
  (200, .union 1604 1356), (643, .union 1608 1031), (276, .union 1608 1316), (715, .union 1608 1542), (469, .union 1609 7),
  (469, .union 1610 7), (469, .union 1612 7), (1150, .union 1632 7), (1294, .union 1648 7), (1675, .union 1792 7),
  (209, .union 1792 97), (151, .union 1792 332), (579, .union 1793 13), (208, .union 1793 99), (526, .union 1793 323),
  (398, .union 1794 45), (362, .union 1794 71), (141, .union 1794 106), (413, .union 1794 610), (77, .union 1795 100),
  (352, .union 1796 14), (800, .union 1796 98), (161, .union 1796 579), (77, .union 1797 13), (77, .union 1798 291),
  (1798, .union 1800 7), (669, .union 1801 7), (669, .union 1802 7), (350, .union 1804 1290), (319, .union 1804 1549),
  (1313, .union 1824 7), (77, .union 1825 7), (77, .union 1826 7), (77, .union 1828 7), (669, .union 1832 7),
  (1313, .union 1856 7), (77, .union 1857 7), (77, .union 1858 7), (77, .union 1860 7), (669, .union 1864 7),
  (229, .union 1920 100), (362, .union 1920 101), (168, .union 1920 105), (1521, .union 1920 113), (193, .union 1920 609),
  (1494, .union 1921 7), (515, .union 1922 7), (163, .union 1922 554), (499, .union 1922 582), (316, .union 1922 1098),
  (223, .union 1924 106), (198, .union 1924 108), (525, .union 1924 586), (549, .union 1924 626), (1715, .union 1928 7),
  (371, .union 1928 1541), (699, .union 1929 7), (506, .union 1930 7), (34, .union 1930 11), (160, .union 1930 1289),
  (699, .union 1932 7), (1494, .union 1952 7), (166, .union 1960 774), (534, .union 1960 1546), (1494, .union 1984 7),
  (699, .union 1992 7), (11000, .known 2047), (7294, .known 2046), (7294, .known 2045), (7294, .known 2043),
  (8424, .known 2039), (10000, .known 2031), (10000, .known 1919), (1422, .fixed 289 false), (1422, .fixed 290 false),
  (1422, .fixed 292 false), (1798, .fixed 296 false), (1422, .fixed 321 false), (1422, .fixed 322 false), (1422, .fixed 324 false),
  (1798, .fixed 328 false), (1593, .fixed 545 false), (1593, .fixed 546 false), (1593, .fixed 548 false), (1969, .fixed 552 false),
  (1593, .fixed 577 false), (1593, .fixed 578 false), (1593, .fixed 580 false), (1969, .fixed 584 false), (1609, .fixed 1057 false),
  (1609, .fixed 1058 false), (1609, .fixed 1060 false), (1985, .fixed 1064 false), (1609, .fixed 1089 false), (1609, .fixed 1090 false),
  (1609, .fixed 1092 false), (1985, .fixed 1096 false), (1422, .fixed 259 false), (1422, .fixed 261 false), (1422, .fixed 262 false),
  (1798, .fixed 265 false), (1798, .fixed 266 false), (1798, .fixed 268 false), (1593, .fixed 515 false), (1593, .fixed 517 false),
  (1593, .fixed 518 false), (1969, .fixed 521 false), (1969, .fixed 522 false), (1969, .fixed 524 false), (1609, .fixed 1027 false),
  (1609, .fixed 1029 false), (1609, .fixed 1030 false), (1985, .fixed 1033 false), (1985, .fixed 1034 false), (1985, .fixed 1036 false),
  (1294, .fixed 35 false), (1294, .fixed 37 false), (1294, .fixed 38 false), (1671, .fixed 41 false), (1671, .fixed 42 false),
  (1671, .fixed 44 false), (1294, .fixed 67 false), (1294, .fixed 69 false), (1294, .fixed 70 false), (1671, .fixed 73 false),
  (1671, .fixed 74 false), (1671, .fixed 76 false), (1720, .fixed 769 false), (1720, .fixed 770 false), (1720, .fixed 772 false),
  (2097, .fixed 776 false), (1736, .fixed 1281 false), (1736, .fixed 1282 false), (1736, .fixed 1284 false), (2113, .fixed 1288 false),
  (1907, .fixed 1537 false), (1907, .fixed 1538 false), (1907, .fixed 1540 false), (2284, .fixed 1544 false), (1720, .fixed 800 false),
  (1720, .fixed 832 false), (1736, .fixed 1312 false), (1736, .fixed 1344 false), (1907, .fixed 1568 false), (1907, .fixed 1600 false),
  (96436, .fixed 7 true)]

def sixTree18Node19 : ShapeUnsat 11 sixTree18Shape sixTree18Fix19 :=
  .leaf sixTree18Combo19 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix19
    sixTree18Combo19 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node19

end UnionClosedBoundary.FiniteMask
