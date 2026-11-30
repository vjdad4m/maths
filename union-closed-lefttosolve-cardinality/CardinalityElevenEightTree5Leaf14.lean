import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo14 : ShapeLPCombo 11 := [
  (14, .score 0), (14, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (26, .score 6), (15, .score 8), (14, .score 10), (78, .union 67 13), (142, .union 67 15),
  (133, .union 67 21), (232, .union 67 28), (33, .union 73 29), (3, .union 84 30), (29, .union 86 28),
  (93, .union 88 67), (33, .union 89 67), (48, .union 100 25), (48, .union 100 30), (50, .union 101 27),
  (71, .union 102 27), (32, .union 108 19), (129, .union 108 67), (30, .union 109 67), (99, .union 116 67),
  (30, .union 117 67), (30, .union 118 67), (99, .union 120 67), (30, .union 121 67), (30, .union 122 67),
  (124, .union 124 67), (98, .union 259 67), (158, .union 261 67), (8, .union 262 67), (51, .union 262 74),
  (44, .union 262 76), (54, .union 262 112), (60, .union 263 67), (69, .union 265 67), (19, .union 265 81),
  (70, .union 265 97), (158, .union 266 67), (60, .union 267 114), (217, .union 268 67), (1, .union 269 29),
  (33, .union 269 67), (20, .union 269 69), (6, .union 269 81), (47, .union 269 97), (30, .union 269 120),
  (100, .union 270 67), (37, .union 270 70), (158, .union 273 67), (69, .union 274 67), (89, .union 274 79),
  (60, .union 275 105), (213, .union 276 67), (4, .union 276 86), (137, .union 277 67), (88, .union 278 84),
  (217, .union 280 67), (133, .union 281 67), (4, .union 281 79), (82, .union 282 7), (14, .union 282 84),
  (214, .union 284 67), (95, .union 285 67), (94, .union 286 67), (13, .union 321 67), (13, .union 322 67),
  (26, .union 324 22), (47, .union 324 26), (73, .union 328 26), (14, .union 336 22), (59, .union 336 26),
  (28, .union 344 29), (113, .union 352 67), (3, .union 353 67), (3, .union 354 67), (80, .union 356 67),
  (80, .union 360 67), (80, .union 368 67), (164, .union 385 67), (257, .union 388 67), (19, .union 390 67),
  (20, .union 390 104), (257, .union 392 67), (92, .union 394 98), (9, .union 396 11), (256, .union 396 67),
  (21, .union 397 27), (155, .union 398 67), (1, .union 398 108), (82, .union 400 31), (168, .union 400 67),
  (9, .union 401 11), (9, .union 402 23), (108, .union 402 67), (13, .union 404 25), (252, .union 404 67),
  (144, .union 405 67), (15, .union 406 67), (99, .union 408 67), (2, .union 408 84), (157, .union 409 67),
  (157, .union 410 67), (250, .union 412 67), (115, .union 413 67), (102, .union 414 67), (11, .union 448 14),
  (69, .union 448 22), (33, .union 448 30), (3, .union 449 29), (3, .union 450 31), (80, .union 452 22),
  (19, .union 456 11), (60, .union 456 23), (53, .union 464 13), (12, .union 464 25), (15, .union 464 31),
  (24, .union 472 7), (131, .union 480 67), (86, .union 484 67), (86, .union 488 67), (86, .union 496 67),
  (106, .union 1027 67), (6, .union 1029 25), (160, .union 1029 67), (53, .union 1030 67), (20, .union 1030 82),
  (93, .union 1030 408), (24, .union 1031 114), (28, .union 1031 394), (10, .union 1031 402), (9, .union 1031 403),
  (67, .union 1033 23), (47, .union 1033 67), (27, .union 1033 77), (25, .union 1033 98), (1, .union 1033 387),
  (166, .union 1034 67), (71, .union 1035 104), (226, .union 1036 67), (56, .union 1037 67), (24, .union 1037 105),
  (68, .union 1037 401), (35, .union 1038 101), (85, .union 1038 113), (29, .union 1038 340), (14, .union 1039 67),
  (166, .union 1041 67), (111, .union 1042 387), (55, .union 1042 391), (47, .union 1043 67), (25, .union 1043 112),
  (226, .union 1044 67), (48, .union 1045 67), (24, .union 1045 76), (76, .union 1045 104), (47, .union 1046 67),
  (20, .union 1046 84), (81, .union 1046 100), (14, .union 1047 67), (226, .union 1048 67), (95, .union 1049 67),
  (53, .union 1049 76), (33, .union 1050 30), (33, .union 1050 78), (44, .union 1050 88), (8, .union 1050 92),
  (30, .union 1050 110), (14, .union 1051 67), (225, .union 1052 67), (113, .union 1053 67), (141, .union 1054 67),
  (8, .union 1089 67), (22, .union 1090 30), (41, .union 1092 26), (40, .union 1092 30), (82, .union 1096 14),
  (40, .union 1100 67), (19, .union 1104 28), (63, .union 1104 29), (40, .union 1108 30), (40, .union 1112 14),
  (121, .union 1120 67), (14, .union 1121 22), (14, .union 1122 11), (91, .union 1124 67), (91, .union 1128 67),
  (37, .union 1132 67), (91, .union 1136 67), (37, .union 1140 67), (37, .union 1144 67), (103, .union 1281 67),
  (103, .union 1282 67), (162, .union 1284 67), (67, .union 1285 67), (67, .union 1286 67), (162, .union 1288 67),
  (67, .union 1289 67), (67, .union 1290 67), (143, .union 1292 67), (162, .union 1296 67), (67, .union 1297 67),
  (67, .union 1298 67), (143, .union 1300 67), (143, .union 1304 67), (101, .union 1308 67), (18, .union 1344 22),
  (9, .union 1376 11), (202, .union 1408 67), (118, .union 1409 67), (59, .union 1410 11), (59, .union 1410 67),
  (194, .union 1412 67), (70, .union 1413 67), (70, .union 1414 67), (194, .union 1416 67), (70, .union 1417 67),
  (70, .union 1418 67), (164, .union 1420 67), (194, .union 1424 67), (70, .union 1425 67), (70, .union 1426 67),
  (164, .union 1428 67), (164, .union 1432 67), (111, .union 1436 67), (9, .union 1472 11), (181, .union 1537 389),
  (25, .union 1537 402), (34, .union 1538 385), (52, .union 1538 390), (67, .union 1538 393), (53, .union 1538 403),
  (122, .union 1539 67), (221, .union 1540 67), (44, .union 1540 73), (57, .union 1541 69), (10, .union 1541 84),
  (14, .union 1541 102), (32, .union 1541 120), (87, .union 1541 390), (39, .union 1542 67), (53, .union 1542 106),
  (98, .union 1542 112), (9, .union 1542 395), (8, .union 1543 391), (68, .union 1543 394), (68, .union 1544 67),
  (197, .union 1544 386), (15, .union 1545 76), (33, .union 1545 85), (10, .union 1545 390), (141, .union 1545 406),
  (187, .union 1546 67), (12, .union 1546 405), (6, .union 1547 67), (8, .union 1547 99), (62, .union 1547 116),
  (266, .union 1548 67), (2, .union 1548 70), (8, .union 1548 389), (5, .union 1549 23), (128, .union 1549 67),
  (37, .union 1549 402), (122, .union 1550 393), (48, .union 1550 395), (7, .union 1551 87), (175, .union 1552 67),
  (57, .union 1552 82), (33, .union 1552 90), (85, .union 1553 67), (7, .union 1553 77), (102, .union 1553 92),
  (5, .union 1553 104), (38, .union 1554 14), (26, .union 1554 74), (135, .union 1554 397), (4, .union 1555 104),
  (72, .union 1555 408), (276, .union 1556 67), (118, .union 1557 67), (52, .union 1557 81), (18, .union 1558 11),
  (41, .union 1558 282), (111, .union 1558 401), (7, .union 1559 11), (262, .union 1560 67), (14, .union 1560 1089),
  (55, .union 1561 7), (32, .union 1561 106), (49, .union 1561 278), (29, .union 1561 332), (6, .union 1561 395),
  (132, .union 1562 67), (38, .union 1562 70), (7, .union 1563 400), (264, .union 1564 67), (118, .union 1565 67),
  (156, .union 1566 67), (93, .union 1600 25), (28, .union 1600 67), (14, .union 1601 25), (14, .union 1602 14),
  (91, .union 1604 13), (91, .union 1608 29), (5, .union 1612 19), (32, .union 1612 25), (88, .union 1616 21),
  (3, .union 1616 25), (37, .union 1620 14), (142, .union 1632 67), (6, .union 1633 67), (6, .union 1634 67),
  (100, .union 1636 67), (100, .union 1640 67), (100, .union 1648 67), (35, .union 1652 67), (202, .union 1792 67),
  (118, .union 1793 67), (68, .union 1794 19), (50, .union 1794 67), (194, .union 1796 67), (70, .union 1797 67),
  (70, .union 1798 67), (194, .union 1800 67), (70, .union 1801 67), (70, .union 1802 67), (164, .union 1804 67),
  (194, .union 1808 67), (70, .union 1809 67), (70, .union 1810 67), (164, .union 1812 67), (164, .union 1816 67),
  (111, .union 1820 67), (9, .union 1856 67), (245, .union 1920 67), (133, .union 1921 67), (9, .union 1922 11),
  (57, .union 1922 19), (66, .union 1922 67), (226, .union 1924 67), (254, .union 1925 67), (126, .union 1926 67),
  (226, .union 1928 67), (74, .union 1929 67), (271, .union 1930 67), (185, .union 1932 67), (226, .union 1936 67),
  (74, .union 1937 67), (74, .union 1938 67), (185, .union 1940 67), (185, .union 1944 67), (1100, .known 2047),
  (702, .known 2046), (702, .known 2045), (881, .known 2043), (881, .known 2039), (881, .known 2031),
  (1000, .known 2015), (1000, .known 1919), (1000, .known 1535), (20998, .fixed 67 true)]

def eightTree5Node14 : ShapeUnsat 11 eightTree5Shape eightTree5Fix14 :=
  .leaf eightTree5Combo14 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix14
    eightTree5Combo14 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node14

end UnionClosedBoundary.FiniteMask
