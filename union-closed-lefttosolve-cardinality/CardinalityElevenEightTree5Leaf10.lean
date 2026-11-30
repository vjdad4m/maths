import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo10 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (7, .score 4),
  (24, .score 6), (22, .score 8), (16, .score 10), (21, .union 77 27), (82, .union 83 31),
  (17, .union 99 15), (83, .union 101 27), (4, .union 101 29), (4, .union 102 30), (44, .union 105 31),
  (4, .union 114 27), (4, .union 116 23), (72, .union 263 120), (19, .union 263 121), (1, .union 267 106),
  (89, .union 267 124), (91, .union 269 114), (9, .union 270 31), (82, .union 270 86), (68, .union 275 103),
  (32, .union 275 114), (11, .union 277 117), (89, .union 277 118), (70, .union 278 117), (30, .union 278 120),
  (5, .union 281 87), (5, .union 281 91), (91, .union 281 105), (56, .union 282 101), (44, .union 282 116),
  (5, .union 283 93), (22, .union 283 122), (69, .union 284 15), (5, .union 284 94), (26, .union 284 99),
  (26, .union 352 286), (11, .union 356 23), (10, .union 389 99), (12, .union 390 85), (68, .union 391 122),
  (82, .union 394 116), (45, .union 396 29), (107, .union 396 352), (9, .union 396 354), (100, .union 397 352),
  (57, .union 401 29), (19, .union 401 285), (94, .union 401 352), (54, .union 402 15), (94, .union 402 352),
  (11, .union 402 353), (11, .union 402 360), (111, .union 403 352), (21, .union 404 15), (126, .union 404 29),
  (22, .union 404 31), (22, .union 407 352), (111, .union 410 352), (22, .union 411 352), (111, .union 412 352),
  (268, .union 413 352), (11, .union 449 31), (11, .union 450 27), (11, .union 452 368), (4, .union 456 285),
  (7, .union 456 368), (20, .union 464 31), (80, .union 480 30), (2, .union 481 354), (2, .union 482 285),
  (2, .union 484 368), (2, .union 488 285), (13, .union 496 15), (8, .union 1031 105), (82, .union 1035 89),
  (7, .union 1035 109), (50, .union 1037 120), (100, .union 1037 395), (10, .union 1038 113), (84, .union 1043 108),
  (2, .union 1043 406), (73, .union 1043 448), (82, .union 1045 92), (76, .union 1045 408), (59, .union 1046 108),
  (100, .union 1046 387), (42, .union 1049 77), (78, .union 1049 110), (100, .union 1050 398), (69, .union 1052 85),
  (89, .union 1052 115), (9, .union 1112 30), (1, .union 1120 85), (71, .union 1120 121), (39, .union 1120 1049),
  (69, .union 1121 352), (69, .union 1122 352), (69, .union 1124 352), (69, .union 1128 352), (78, .union 1136 352),
  (18, .union 1283 352), (18, .union 1286 23), (18, .union 1289 352), (18, .union 1290 352), (18, .union 1292 23),
  (27, .union 1297 352), (27, .union 1298 1053), (27, .union 1300 352), (98, .union 1408 1051), (35, .union 1408 1054),
  (87, .union 1409 352), (38, .union 1410 15), (1, .union 1412 29), (11, .union 1414 15), (61, .union 1416 113),
  (26, .union 1416 114), (11, .union 1418 352), (11, .union 1420 352), (96, .union 1424 352), (22, .union 1425 352),
  (22, .union 1426 352), (22, .union 1428 352), (22, .union 1432 352), (71, .union 1539 27), (10, .union 1539 103),
  (80, .union 1539 113), (59, .union 1539 1050), (139, .union 1541 102), (9, .union 1541 117), (60, .union 1541 1035),
  (11, .union 1541 1411), (44, .union 1542 23), (141, .union 1542 106), (33, .union 1542 405), (61, .union 1543 387),
  (111, .union 1543 409), (41, .union 1545 390), (109, .union 1545 406), (69, .union 1545 1031), (30, .union 1546 389),
  (32, .union 1546 391), (79, .union 1546 394), (78, .union 1546 405), (23, .union 1547 99), (22, .union 1547 116),
  (21, .union 1548 99), (78, .union 1548 107), (119, .union 1548 389), (45, .union 1549 99), (127, .union 1549 1547),
  (11, .union 1550 30), (160, .union 1550 393), (349, .union 1551 352), (73, .union 1553 71), (73, .union 1553 78),
  (73, .union 1553 1031), (9, .union 1553 1120), (128, .union 1554 30), (55, .union 1554 408), (45, .union 1554 1038),
  (73, .union 1555 75), (71, .union 1555 109), (38, .union 1555 408), (42, .union 1556 23), (10, .union 1556 77),
  (82, .union 1556 90), (94, .union 1556 1038), (183, .union 1557 352), (183, .union 1558 352), (265, .union 1559 352),
  (9, .union 1560 1105), (9, .union 1560 1106), (9, .union 1560 1108), (18, .union 1560 1285), (27, .union 1560 1304),
  (49, .union 1560 1410), (86, .union 1560 1412), (11, .union 1560 1413), (11, .union 1560 1417), (183, .union 1561 352),
  (183, .union 1562 352), (236, .union 1563 352), (183, .union 1564 352), (107, .union 1565 390), (385, .union 1566 352),
  (87, .union 1600 352), (31, .union 1600 1047), (52, .union 1601 352), (17, .union 1601 1054), (52, .union 1602 352),
  (17, .union 1602 1054), (52, .union 1604 352), (17, .union 1604 1047), (69, .union 1608 352), (78, .union 1616 352),
  (96, .union 1632 23), (42, .union 1632 27), (74, .union 1633 352), (74, .union 1634 352), (74, .union 1636 352),
  (74, .union 1640 352), (85, .union 1648 352), (9, .union 1792 399), (53, .union 1792 1039), (32, .union 1792 1047),
  (10, .union 1792 1053), (29, .union 1792 1054), (87, .union 1793 352), (87, .union 1794 352), (11, .union 1795 352),
  (87, .union 1796 352), (11, .union 1797 352), (11, .union 1798 352), (70, .union 1800 352), (17, .union 1800 1039),
  (11, .union 1801 352), (11, .union 1802 352), (11, .union 1804 352), (15, .union 1808 271), (36, .union 1808 352),
  (44, .union 1808 1053), (22, .union 1809 352), (22, .union 1810 352), (22, .union 1812 352), (48, .union 1816 352),
  (26, .union 1920 279), (112, .union 1920 352), (17, .union 1920 1047), (95, .union 1921 352), (95, .union 1922 352),
  (3, .union 1923 352), (95, .union 1924 352), (3, .union 1925 352), (3, .union 1926 352), (95, .union 1928 352),
  (3, .union 1929 352), (82, .union 1930 352), (3, .union 1932 352), (106, .union 1936 352), (17, .union 1937 1039),
  (17, .union 1938 1053), (17, .union 1940 352), (17, .union 1944 352), (1100, .known 2047), (838, .known 2046),
  (838, .known 2045), (838, .known 2043), (838, .known 2039), (859, .known 2031), (1000, .known 2015),
  (1000, .known 1919), (1000, .known 1535), (122, .fixed 67 false), (122, .fixed 69 false), (122, .fixed 70 false),
  (122, .fixed 73 false), (122, .fixed 74 false), (122, .fixed 76 false), (129, .fixed 81 false), (129, .fixed 82 false),
  (129, .fixed 84 false), (129, .fixed 88 false), (136, .fixed 259 false), (136, .fixed 261 false), (136, .fixed 262 false),
  (136, .fixed 265 false), (136, .fixed 266 false), (136, .fixed 268 false), (143, .fixed 273 false), (143, .fixed 274 false),
  (143, .fixed 276 false), (143, .fixed 280 false), (181, .fixed 1027 false), (181, .fixed 1029 false), (181, .fixed 1030 false),
  (181, .fixed 1033 false), (181, .fixed 1034 false), (181, .fixed 1036 false), (188, .fixed 1041 false), (188, .fixed 1042 false),
  (188, .fixed 1044 false), (188, .fixed 1048 false), (176, .fixed 97 false), (176, .fixed 98 false), (176, .fixed 100 false),
  (176, .fixed 104 false), (183, .fixed 112 false), (190, .fixed 385 false), (190, .fixed 386 false), (190, .fixed 388 false),
  (190, .fixed 392 false), (197, .fixed 400 false), (235, .fixed 1537 false), (235, .fixed 1538 false), (235, .fixed 1540 false),
  (235, .fixed 1544 false), (242, .fixed 1552 false), (19, .fixed 321 false), (19, .fixed 322 false), (19, .fixed 324 false),
  (19, .fixed 328 false), (26, .fixed 336 false), (65, .fixed 1089 false), (65, .fixed 1090 false), (65, .fixed 1092 false),
  (65, .fixed 1096 false), (72, .fixed 1104 false), (79, .fixed 1281 false), (79, .fixed 1282 false), (79, .fixed 1284 false),
  (79, .fixed 1288 false), (86, .fixed 1296 false), (238, .fixed 7 false), (238, .fixed 11 false), (238, .fixed 13 false),
  (238, .fixed 14 false), (245, .fixed 19 false), (245, .fixed 21 false), (245, .fixed 22 false), (245, .fixed 25 false),
  (245, .fixed 26 false), (245, .fixed 28 false), (5942, .fixed 352 true)]

def eightTree5Node10 : ShapeUnsat 11 eightTree5Shape eightTree5Fix10 :=
  .leaf eightTree5Combo10 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix10
    eightTree5Combo10 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node10

end UnionClosedBoundary.FiniteMask
