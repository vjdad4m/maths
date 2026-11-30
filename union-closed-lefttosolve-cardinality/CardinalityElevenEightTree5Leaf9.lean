import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo9 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (7, .score 4),
  (25, .score 6), (22, .score 8), (15, .score 10), (17, .union 75 15), (15, .union 77 31),
  (75, .union 83 29), (6, .union 85 29), (6, .union 90 27), (16, .union 102 30), (29, .union 105 102),
  (56, .union 108 27), (16, .union 113 27), (16, .union 113 29), (16, .union 113 102), (61, .union 114 29),
  (11, .union 263 31), (80, .union 263 121), (11, .union 267 103), (80, .union 267 122), (35, .union 269 120),
  (55, .union 269 124), (30, .union 270 99), (61, .union 270 108), (75, .union 275 86), (25, .union 275 99),
  (57, .union 277 101), (7, .union 277 105), (36, .union 277 106), (100, .union 278 105), (20, .union 281 108),
  (80, .union 281 117), (71, .union 282 15), (29, .union 282 113), (25, .union 283 124), (100, .union 284 106),
  (9, .union 356 23), (3, .union 387 115), (145, .union 389 116), (74, .union 394 89), (80, .union 394 99),
  (60, .union 396 29), (34, .union 396 31), (25, .union 396 285), (14, .union 397 27), (16, .union 398 101),
  (74, .union 401 27), (9, .union 401 360), (61, .union 402 27), (9, .union 402 354), (9, .union 403 353),
  (18, .union 403 368), (6, .union 403 389), (78, .union 403 393), (44, .union 404 23), (54, .union 404 31),
  (18, .union 405 71), (86, .union 409 397), (9, .union 449 31), (9, .union 450 29), (9, .union 452 393),
  (9, .union 456 390), (18, .union 464 31), (80, .union 480 23), (21, .union 1031 390), (32, .union 1031 395),
  (100, .union 1031 402), (48, .union 1035 71), (101, .union 1037 120), (42, .union 1037 396), (29, .union 1038 118),
  (9, .union 1106 1037), (9, .union 1108 23), (55, .union 1124 15), (15, .union 1124 1035), (14, .union 1128 31),
  (48, .union 1128 404), (80, .union 1136 1039), (25, .union 1283 31), (25, .union 1285 408), (8, .union 1292 23),
  (25, .union 1344 286), (70, .union 1344 407), (111, .union 1344 410), (233, .union 1344 411), (111, .union 1344 412),
  (192, .union 1344 413), (161, .union 1344 1043), (161, .union 1344 1045), (161, .union 1344 1046), (161, .union 1344 1049),
  (161, .union 1344 1050), (100, .union 1344 1051), (161, .union 1344 1052), (100, .union 1344 1053), (100, .union 1344 1054),
  (9, .union 1344 1112), (71, .union 1344 1121), (71, .union 1344 1122), (25, .union 1344 1286), (25, .union 1344 1289),
  (25, .union 1344 1290), (34, .union 1344 1297), (34, .union 1344 1298), (34, .union 1344 1300), (34, .union 1344 1304),
  (96, .union 1409 1344), (31, .union 1412 113), (20, .union 1414 1411), (36, .union 1416 113), (50, .union 1416 387),
  (10, .union 1416 389), (11, .union 1417 496), (9, .union 1417 1128), (20, .union 1418 1344), (20, .union 1420 1344),
  (105, .union 1424 1344), (31, .union 1425 1344), (31, .union 1426 1344), (31, .union 1428 1344), (31, .union 1432 1344),
  (1, .union 1539 89), (40, .union 1539 101), (52, .union 1539 102), (109, .union 1539 390), (12, .union 1539 406),
  (9, .union 1539 1105), (58, .union 1541 103), (94, .union 1541 405), (71, .union 1541 1035), (75, .union 1542 15),
  (22, .union 1542 102), (84, .union 1542 114), (133, .union 1543 408), (25, .union 1543 409), (17, .union 1543 1292),
  (99, .union 1545 406), (123, .union 1545 1038), (100, .union 1546 391), (7, .union 1546 394), (96, .union 1546 1410),
  (20, .union 1546 1413), (109, .union 1547 387), (25, .union 1547 404), (116, .union 1548 30), (68, .union 1548 395),
  (38, .union 1548 398), (69, .union 1549 107), (65, .union 1549 1412), (41, .union 1549 1547), (75, .union 1550 393),
  (88, .union 1550 401), (13, .union 1550 408), (20, .union 1551 414), (386, .union 1551 1344), (50, .union 1553 23),
  (66, .union 1553 78), (75, .union 1553 92), (42, .union 1553 1542), (48, .union 1554 75), (69, .union 1554 109),
  (69, .union 1554 110), (45, .union 1554 398), (50, .union 1555 77), (77, .union 1555 115), (95, .union 1556 30),
  (69, .union 1556 85), (69, .union 1556 90), (186, .union 1557 1344), (186, .union 1558 1344), (201, .union 1559 1344),
  (232, .union 1560 1344), (186, .union 1561 1344), (186, .union 1562 1344), (109, .union 1563 1344), (186, .union 1564 1344),
  (23, .union 1565 390), (320, .union 1566 1344), (71, .union 1601 1344), (71, .union 1602 1344), (71, .union 1604 1344),
  (71, .union 1608 1344), (80, .union 1616 1344), (22, .union 1632 101), (51, .union 1632 118), (9, .union 1632 120),
  (58, .union 1632 1555), (75, .union 1633 1344), (75, .union 1634 1344), (75, .union 1636 1344), (75, .union 1640 1344),
  (86, .union 1648 1344), (96, .union 1793 1344), (96, .union 1794 1344), (20, .union 1795 1344), (96, .union 1796 1344),
  (20, .union 1797 1344), (20, .union 1798 1344), (96, .union 1800 1344), (20, .union 1801 1344), (20, .union 1802 1344),
  (20, .union 1804 1344), (14, .union 1808 271), (8, .union 1808 279), (7, .union 1808 399), (76, .union 1808 1344),
  (31, .union 1809 1344), (31, .union 1810 1344), (31, .union 1812 1344), (31, .union 1816 1344), (80, .union 1920 1344),
  (86, .union 1920 1565), (106, .union 1921 1344), (106, .union 1922 1344), (14, .union 1923 1344), (106, .union 1924 1344),
  (14, .union 1925 1344), (14, .union 1926 1344), (106, .union 1928 1344), (14, .union 1929 1344), (117, .union 1930 1344),
  (14, .union 1932 1344), (17, .union 1936 279), (100, .union 1936 1047), (27, .union 1937 23), (18, .union 1938 1035),
  (9, .union 1938 1039), (27, .union 1940 1344), (27, .union 1944 1344), (1100, .known 2047), (835, .known 2046),
  (835, .known 2045), (835, .known 2043), (835, .known 2039), (857, .known 2031), (1000, .known 2015),
  (1000, .known 1919), (1000, .known 1535), (117, .fixed 67 false), (117, .fixed 69 false), (117, .fixed 70 false),
  (117, .fixed 73 false), (117, .fixed 74 false), (117, .fixed 76 false), (124, .fixed 81 false), (124, .fixed 82 false),
  (124, .fixed 84 false), (124, .fixed 88 false), (137, .fixed 259 false), (137, .fixed 261 false), (137, .fixed 262 false),
  (137, .fixed 265 false), (137, .fixed 266 false), (137, .fixed 268 false), (144, .fixed 273 false), (144, .fixed 274 false),
  (144, .fixed 276 false), (144, .fixed 280 false), (184, .fixed 1027 false), (184, .fixed 1029 false), (184, .fixed 1030 false),
  (184, .fixed 1033 false), (184, .fixed 1034 false), (184, .fixed 1036 false), (192, .fixed 1041 false), (192, .fixed 1042 false),
  (192, .fixed 1044 false), (192, .fixed 1048 false), (172, .fixed 97 false), (172, .fixed 98 false), (172, .fixed 100 false),
  (172, .fixed 104 false), (179, .fixed 112 false), (192, .fixed 385 false), (192, .fixed 386 false), (192, .fixed 388 false),
  (192, .fixed 392 false), (199, .fixed 400 false), (239, .fixed 1537 false), (239, .fixed 1538 false), (239, .fixed 1540 false),
  (239, .fixed 1544 false), (246, .fixed 1552 false), (18, .fixed 321 false), (18, .fixed 322 false), (18, .fixed 324 false),
  (18, .fixed 328 false), (25, .fixed 336 false), (66, .fixed 1089 false), (66, .fixed 1090 false), (66, .fixed 1092 false),
  (66, .fixed 1096 false), (73, .fixed 1104 false), (86, .fixed 1281 false), (86, .fixed 1282 false), (86, .fixed 1284 false),
  (86, .fixed 1288 false), (93, .fixed 1296 false), (235, .fixed 7 false), (235, .fixed 11 false), (235, .fixed 13 false),
  (235, .fixed 14 false), (243, .fixed 19 false), (243, .fixed 21 false), (243, .fixed 22 false), (243, .fixed 25 false),
  (243, .fixed 26 false), (243, .fixed 28 false), (73, .fixed 352 false), (73, .fixed 448 false), (121, .fixed 1120 false),
  (140, .fixed 1408 false), (121, .fixed 1600 false), (140, .fixed 1792 false), (7149, .fixed 1344 true)]

def eightTree5Node9 : ShapeUnsat 11 eightTree5Shape eightTree5Fix9 :=
  .leaf eightTree5Combo9 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix9
    eightTree5Combo9 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node9

end UnionClosedBoundary.FiniteMask
