import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo8 : ShapeLPCombo 11 := [
  (10, .score 0), (12, .score 1), (9, .score 2), (8, .score 3), (6, .score 4),
  (24, .score 6), (16, .score 8), (16, .score 10), (20, .union 75 71), (44, .union 77 71),
  (1, .union 78 30), (23, .union 78 71), (34, .union 83 71), (46, .union 85 30), (39, .union 86 71),
  (3, .union 87 29), (25, .union 89 27), (27, .union 89 29), (38, .union 92 30), (12, .union 92 90),
  (41, .union 101 29), (75, .union 101 31), (32, .union 102 31), (17, .union 102 89), (77, .union 105 27),
  (106, .union 106 71), (13, .union 107 85), (6, .union 109 71), (37, .union 109 90), (29, .union 114 29),
  (92, .union 114 71), (30, .union 115 15), (85, .union 263 71), (95, .union 267 71), (120, .union 269 71),
  (100, .union 270 71), (46, .union 275 71), (63, .union 275 124), (134, .union 277 71), (114, .union 278 71),
  (144, .union 281 71), (125, .union 282 71), (35, .union 283 71), (149, .union 284 71), (13, .union 344 71),
  (62, .union 356 71), (166, .union 387 71), (45, .union 389 71), (91, .union 389 99), (49, .union 391 122),
  (3, .union 391 344), (182, .union 394 71), (105, .union 395 71), (84, .union 396 71), (74, .union 396 368),
  (73, .union 397 360), (3, .union 397 390), (10, .union 398 118), (174, .union 401 71), (57, .union 402 353),
  (49, .union 403 396), (8, .union 404 29), (45, .union 405 71), (128, .union 406 71), (231, .union 408 71),
  (15, .union 409 403), (47, .union 411 71), (30, .union 412 29), (41, .union 412 391), (107, .union 413 71),
  (17, .union 414 407), (29, .union 449 30), (37, .union 450 27), (27, .union 452 393), (73, .union 456 412),
  (39, .union 464 27), (8, .union 472 71), (144, .union 480 71), (37, .union 481 404), (22, .union 481 464),
  (35, .union 482 393), (12, .union 484 285), (53, .union 484 393), (42, .union 488 393), (36, .union 488 452),
  (85, .union 1031 71), (95, .union 1035 71), (120, .union 1037 71), (100, .union 1038 71), (109, .union 1043 71),
  (114, .union 1046 71), (144, .union 1049 71), (125, .union 1050 71), (149, .union 1052 71), (5, .union 1108 71),
  (15, .union 1112 71), (42, .union 1121 401), (37, .union 1122 390), (20, .union 1124 402), (50, .union 1128 285),
  (22, .union 1128 1124), (82, .union 1136 404), (5, .union 1136 1124), (26, .union 1283 404), (51, .union 1285 71),
  (31, .union 1286 71), (61, .union 1289 410), (66, .union 1292 71), (44, .union 1297 15), (31, .union 1297 496),
  (28, .union 1298 412), (28, .union 1298 1053), (27, .union 1300 409), (4, .union 1300 1051), (91, .union 1304 23),
  (4, .union 1376 285), (44, .union 1409 15), (13, .union 1409 409), (25, .union 1409 464), (24, .union 1409 1053),
  (21, .union 1411 71), (138, .union 1412 71), (27, .union 1414 71), (148, .union 1416 71), (64, .union 1417 496),
  (40, .union 1418 404), (23, .union 1420 403), (47, .union 1420 1045), (34, .union 1424 23), (18, .union 1424 29),
  (37, .union 1424 354), (31, .union 1424 389), (41, .union 1424 1054), (35, .union 1425 410), (31, .union 1425 1051),
  (15, .union 1425 1124), (45, .union 1426 410), (5, .union 1426 1039), (35, .union 1428 15), (6, .union 1428 402),
  (28, .union 1428 449), (47, .union 1432 29), (53, .union 1432 390), (4, .union 1472 393), (166, .union 1539 71),
  (15, .union 1541 71), (49, .union 1541 105), (114, .union 1541 120), (131, .union 1542 108), (37, .union 1542 113),
  (22, .union 1543 71), (70, .union 1543 116), (98, .union 1545 71), (101, .union 1545 398), (3, .union 1545 1542),
  (108, .union 1546 405), (54, .union 1546 1410), (75, .union 1547 116), (30, .union 1547 390), (207, .union 1548 71),
  (38, .union 1549 23), (67, .union 1549 71), (24, .union 1549 389), (7, .union 1549 1426), (111, .union 1550 409),
  (216, .union 1553 71), (131, .union 1554 71), (24, .union 1554 92), (41, .union 1554 1300), (69, .union 1555 30),
  (19, .union 1555 110), (35, .union 1555 397), (5, .union 1556 23), (41, .union 1556 286), (103, .union 1557 113),
  (5, .union 1557 117), (44, .union 1557 402), (16, .union 1558 124), (13, .union 1558 368), (48, .union 1558 390),
  (26, .union 1558 393), (25, .union 1558 397), (22, .union 1559 414), (42, .union 1560 1290), (9, .union 1560 1300),
  (26, .union 1560 1409), (59, .union 1560 1410), (51, .union 1560 1413), (18, .union 1560 1428), (165, .union 1561 71),
  (141, .union 1562 71), (17, .union 1563 71), (15, .union 1563 393), (171, .union 1564 71), (68, .union 1565 402),
  (40, .union 1566 71), (4, .union 1601 118), (54, .union 1601 1556), (8, .union 1602 71), (30, .union 1602 1556),
  (37, .union 1604 403), (26, .union 1604 1560), (40, .union 1608 102), (33, .union 1608 1556), (87, .union 1616 1045),
  (144, .union 1632 71), (59, .union 1633 71), (20, .union 1634 1546), (14, .union 1634 1556), (49, .union 1636 71),
  (16, .union 1636 1121), (55, .union 1640 117), (22, .union 1640 118), (95, .union 1648 71), (133, .union 1793 71),
  (113, .union 1794 71), (21, .union 1795 71), (138, .union 1796 71), (51, .union 1797 71), (27, .union 1798 71),
  (148, .union 1800 71), (64, .union 1801 71), (40, .union 1802 71), (70, .union 1804 71), (162, .union 1808 71),
  (81, .union 1809 71), (57, .union 1810 71), (87, .union 1812 71), (100, .union 1816 71), (4, .union 1856 71),
  (156, .union 1920 71), (41, .union 1920 120), (22, .union 1920 279), (151, .union 1921 71), (98, .union 1922 71),
  (29, .union 1922 404), (5, .union 1923 340), (152, .union 1924 71), (5, .union 1924 271), (7, .union 1925 102),
  (44, .union 1925 1556), (12, .union 1926 1541), (11, .union 1926 1923), (170, .union 1928 71), (66, .union 1929 71),
  (91, .union 1930 71), (73, .union 1932 71), (187, .union 1936 71), (87, .union 1937 71), (58, .union 1938 71),
  (94, .union 1940 71), (73, .union 1944 121), (22, .union 1944 1047), (14, .union 1944 1053), (1100, .known 2047),
  (798, .known 2046), (751, .known 2045), (809, .known 2043), (833, .known 2039), (867, .known 2031),
  (1000, .known 2015), (1000, .known 1919), (1000, .known 1535), (82, .fixed 67 false), (101, .fixed 69 false),
  (86, .fixed 70 false), (109, .fixed 73 false), (94, .fixed 74 false), (113, .fixed 76 false), (120, .fixed 81 false),
  (105, .fixed 82 false), (124, .fixed 84 false), (132, .fixed 88 false), (141, .fixed 259 false), (160, .fixed 261 false),
  (144, .fixed 262 false), (168, .fixed 265 false), (153, .fixed 266 false), (172, .fixed 268 false), (179, .fixed 273 false),
  (164, .fixed 274 false), (183, .fixed 276 false), (191, .fixed 280 false), (141, .fixed 1027 false), (160, .fixed 1029 false),
  (144, .fixed 1030 false), (168, .fixed 1033 false), (153, .fixed 1034 false), (172, .fixed 1036 false), (179, .fixed 1041 false),
  (164, .fixed 1042 false), (183, .fixed 1044 false), (191, .fixed 1048 false), (165, .fixed 97 false), (149, .fixed 98 false),
  (169, .fixed 100 false), (177, .fixed 104 false), (188, .fixed 112 false), (223, .fixed 385 false), (208, .fixed 386 false),
  (227, .fixed 388 false), (235, .fixed 392 false), (246, .fixed 400 false), (223, .fixed 1537 false), (208, .fixed 1538 false),
  (227, .fixed 1540 false), (235, .fixed 1544 false), (246, .fixed 1552 false), (56, .fixed 321 false), (40, .fixed 322 false),
  (59, .fixed 324 false), (68, .fixed 328 false), (79, .fixed 336 false), (56, .fixed 1089 false), (40, .fixed 1090 false),
  (59, .fixed 1092 false), (68, .fixed 1096 false), (79, .fixed 1104 false), (114, .fixed 1281 false), (99, .fixed 1282 false),
  (118, .fixed 1284 false), (126, .fixed 1288 false), (137, .fixed 1296 false), (186, .fixed 7 false), (194, .fixed 11 false),
  (213, .fixed 13 false), (198, .fixed 14 false), (205, .fixed 19 false), (224, .fixed 21 false), (209, .fixed 22 false),
  (233, .fixed 25 false), (217, .fixed 26 false), (236, .fixed 28 false), (123, .fixed 352 false), (123, .fixed 448 false),
  (123, .fixed 1120 false), (182, .fixed 1408 false), (123, .fixed 1600 false), (182, .fixed 1792 false), (14, .fixed 1344 false),
  (9078, .fixed 71 true)]

def eightTree5Node8 : ShapeUnsat 11 eightTree5Shape eightTree5Fix8 :=
  .leaf eightTree5Combo8 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix8
    eightTree5Combo8 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node8

end UnionClosedBoundary.FiniteMask
