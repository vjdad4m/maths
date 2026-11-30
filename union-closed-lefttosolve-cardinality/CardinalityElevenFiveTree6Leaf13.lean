import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo13 : ShapeLPCombo 11 := [
  (19, .score 0), (18, .score 1), (8, .score 2), (10, .score 3), (3, .score 4),
  (22, .score 7), (10, .score 8), (6, .score 9), (4, .score 10), (89, .union 131 7),
  (77, .union 131 11), (146, .union 131 13), (59, .union 131 19), (171, .union 131 21), (186, .union 131 26),
  (255, .union 131 28), (80, .union 131 29), (12, .union 133 131), (36, .union 137 131), (1, .union 138 131),
  (93, .union 140 131), (2, .union 152 131), (68, .union 156 22), (34, .union 259 131), (7, .union 263 131),
  (14, .union 268 15), (53, .union 268 19), (30, .union 268 22), (70, .union 268 23), (55, .union 268 27),
  (63, .union 268 29), (74, .union 268 30), (1119, .union 268 131), (45, .union 268 133), (65, .union 268 134),
  (9, .union 268 137), (52, .union 268 138), (89, .union 268 145), (97, .union 268 146), (43, .union 268 148),
  (29, .union 268 149), (39, .union 268 150), (151, .union 268 152), (14, .union 268 153), (24, .union 268 154),
  (38, .union 268 259), (55, .union 269 14), (29, .union 270 140), (19, .union 270 156), (49, .union 275 131),
  (208, .union 276 131), (137, .union 277 131), (6, .union 278 148), (60, .union 278 268), (238, .union 280 131),
  (26, .union 281 156), (128, .union 282 131), (4, .union 282 281), (220, .union 284 131), (74, .union 285 148),
  (227, .union 286 131), (40, .union 385 131), (48, .union 386 131), (116, .union 388 131), (105, .union 392 131),
  (148, .union 400 131), (45, .union 412 22), (101, .union 412 131), (7, .union 412 401), (102, .union 515 268),
  (46, .union 519 131), (31, .union 523 131), (180, .union 524 131), (119, .union 525 131), (129, .union 526 268),
  (87, .union 531 268), (12, .union 532 131), (267, .union 532 268), (133, .union 533 131), (42, .union 533 148),
  (8, .union 534 19), (10, .union 534 21), (25, .union 534 269), (27, .union 535 268), (268, .union 536 131),
  (150, .union 537 268), (10, .union 538 25), (161, .union 538 268), (259, .union 540 131), (98, .union 541 131),
  (111, .union 542 131), (70, .union 641 268), (78, .union 642 268), (146, .union 644 131), (4, .union 645 268),
  (15, .union 646 268), (135, .union 648 131), (71, .union 652 131), (17, .union 652 268), (150, .union 656 131),
  (29, .union 656 268), (46, .union 657 268), (56, .union 658 268), (144, .union 660 131), (42, .union 664 131),
  (17, .union 668 131), (43, .union 668 268), (65, .union 769 131), (89, .union 769 268), (162, .union 770 131),
  (24, .union 771 268), (230, .union 772 131), (112, .union 773 268), (123, .union 774 131), (219, .union 776 131),
  (74, .union 777 131), (8, .union 777 268), (16, .union 777 270), (108, .union 778 131), (196, .union 780 131),
  (230, .union 781 131), (163, .union 782 131), (198, .union 784 131), (64, .union 785 408), (252, .union 788 131),
  (90, .union 789 131), (102, .union 790 131), (237, .union 792 131), (72, .union 793 131), (84, .union 794 131),
  (459, .union 796 131), (123, .union 797 131), (149, .union 798 131), (11, .union 896 537), (54, .union 900 22),
  (27, .union 900 131), (64, .union 904 25), (123, .union 912 131), (52, .union 916 131), (34, .union 920 131),
  (66, .union 1027 131), (19, .union 1031 131), (43, .union 1031 896), (49, .union 1035 131), (249, .union 1036 131),
  (1, .union 1037 1031), (95, .union 1038 131), (2, .union 1038 904), (50, .union 1038 1027), (12, .union 1039 268),
  (50, .union 1043 396), (55, .union 1043 412), (214, .union 1044 131), (79, .union 1044 786), (22, .union 1045 14),
  (76, .union 1045 30), (27, .union 1046 408), (56, .union 1046 524), (30, .union 1047 285), (281, .union 1048 131),
  (3, .union 1049 131), (1, .union 1049 786), (58, .union 1050 785), (12, .union 1051 268), (276, .union 1052 131),
  (119, .union 1053 131), (59, .union 1054 131), (73, .union 1054 268), (65, .union 1153 784), (19, .union 1153 1045),
  (77, .union 1154 14), (160, .union 1156 131), (22, .union 1157 268), (32, .union 1158 268), (148, .union 1160 131),
  (18, .union 1162 268), (128, .union 1168 131), (25, .union 1169 664), (4, .union 1172 30), (50, .union 1172 131),
  (39, .union 1176 1169), (23, .union 1180 268), (58, .union 1180 399), (52, .union 1281 1164), (12, .union 1282 25),
  (20, .union 1282 131), (42, .union 1283 131), (216, .union 1284 131), (28, .union 1284 270), (130, .union 1285 131),
  (9, .union 1286 131), (10, .union 1286 285), (11, .union 1286 534), (31, .union 1286 785), (31, .union 1286 1050),
  (47, .union 1286 1281), (207, .union 1288 131), (23, .union 1288 404), (2, .union 1288 1045), (43, .union 1289 131),
  (64, .union 1289 1168), (125, .union 1290 131), (214, .union 1292 131), (43, .union 1293 131), (83, .union 1294 131),
  (276, .union 1296 131), (130, .union 1297 534), (41, .union 1297 1176), (11, .union 1298 896), (53, .union 1298 1037),
  (117, .union 1298 1049), (270, .union 1300 131), (111, .union 1301 399), (124, .union 1302 131), (255, .union 1304 131),
  (93, .union 1305 399), (106, .union 1306 131), (213, .union 1308 131), (117, .union 1310 131), (143, .union 1408 131),
  (11, .union 1410 1172), (18, .union 1412 402), (66, .union 1412 1037), (15, .union 1412 1154), (16, .union 1416 1037),
  (68, .union 1416 1046), (5, .union 1420 131), (84, .union 1424 25), (19, .union 1424 131), (38, .union 1424 1045),
  (73, .union 1428 131), (55, .union 1432 131), (158, .union 1537 131), (39, .union 1537 664), (64, .union 1538 896),
  (74, .union 1538 1170), (68, .union 1538 1176), (17, .union 1539 404), (26, .union 1539 1281), (274, .union 1540 131),
  (25, .union 1541 1050), (143, .union 1541 1282), (25, .union 1542 131), (57, .union 1542 1049), (97, .union 1542 1172),
  (262, .union 1544 131), (23, .union 1545 664), (84, .union 1545 786), (36, .union 1545 1045), (65, .union 1546 404),
  (53, .union 1546 1164), (42, .union 1546 1281), (3, .union 1546 1299), (252, .union 1548 131), (90, .union 1549 131),
  (102, .union 1550 131), (184, .union 1552 131), (41, .union 1552 276), (81, .union 1552 278), (56, .union 1553 131),
  (52, .union 1553 1046), (73, .union 1553 1050), (7, .union 1553 1161), (83, .union 1554 268), (92, .union 1554 281),
  (8, .union 1554 1289), (36, .union 1554 1539), (87, .union 1555 268), (244, .union 1556 131), (64, .union 1556 268),
  (158, .union 1557 131), (171, .union 1558 399), (172, .union 1560 131), (122, .union 1560 268), (140, .union 1561 399),
  (153, .union 1562 131), (260, .union 1564 131), (90, .union 1565 131), (125, .union 1566 131), (173, .union 1664 268),
  (39, .union 1665 268), (49, .union 1666 268), (137, .union 1668 268), (58, .union 1672 131), (44, .union 1672 268),
  (21, .union 1672 1553), (52, .union 1676 131), (9, .union 1680 21), (8, .union 1680 25), (152, .union 1680 268),
  (10, .union 1680 1545), (86, .union 1682 268), (120, .union 1684 399), (102, .union 1688 131), (9, .union 1692 131),
  (257, .union 1792 131), (147, .union 1793 268), (157, .union 1794 268), (245, .union 1796 131), (81, .union 1797 131),
  (94, .union 1798 131), (230, .union 1800 131), (63, .union 1801 131), (76, .union 1802 131), (184, .union 1804 131),
  (110, .union 1805 131), (135, .union 1806 131), (168, .union 1808 131), (118, .union 1808 268), (32, .union 1809 131),
  (100, .union 1809 268), (144, .union 1810 131), (293, .union 1812 131), (44, .union 1813 131), (231, .union 1814 131),
  (234, .union 1816 131), (23, .union 1817 131), (38, .union 1818 131), (469, .union 1820 131), (73, .union 1920 131),
  (43, .union 1920 268), (43, .union 1924 131), (25, .union 1928 131), (315, .union 1932 131), (94, .union 1936 131),
  (145, .union 2016 131), (41, .union 2020 131), (16, .union 2024 131), (110, .union 2032 131), (1100, .known 2047),
  (604, .known 2046), (628, .known 2045), (834, .known 2043), (800, .known 2039), (930, .known 2031),
  (21224, .fixed 131 true), (141, .fixed 261 false), (149, .fixed 262 false), (129, .fixed 265 false), (137, .fixed 266 false),
  (173, .fixed 273 false), (181, .fixed 274 false), (171, .fixed 517 false), (179, .fixed 518 false), (159, .fixed 521 false),
  (167, .fixed 522 false), (203, .fixed 529 false), (211, .fixed 530 false), (184, .fixed 1029 false), (192, .fixed 1030 false),
  (173, .fixed 1033 false), (181, .fixed 1034 false), (216, .fixed 1041 false), (224, .fixed 1042 false), (5336, .fixed 268 true)]

def fiveTree6Node13 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix13 :=
  .leaf fiveTree6Combo13 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix13
    fiveTree6Combo13 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node13

end UnionClosedBoundary.FiniteMask
