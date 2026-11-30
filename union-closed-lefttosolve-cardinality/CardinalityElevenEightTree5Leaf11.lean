import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo11 : ShapeLPCombo 11 := [
  (13, .score 0), (13, .score 1), (12, .score 2), (6, .score 3), (6, .score 4),
  (19, .score 6), (15, .score 8), (15, .score 10), (34, .union 75 7), (15, .union 77 7),
  (19, .union 77 29), (48, .union 78 7), (19, .union 83 7), (14, .union 83 25), (51, .union 85 7),
  (26, .union 86 7), (22, .union 86 28), (72, .union 89 7), (25, .union 89 11), (22, .union 90 7),
  (112, .union 92 7), (27, .union 101 29), (35, .union 102 30), (123, .union 106 7), (123, .union 113 7),
  (27, .union 113 27), (4, .union 113 29), (29, .union 114 25), (137, .union 120 7), (108, .union 121 7),
  (21, .union 263 124), (67, .union 267 102), (56, .union 269 7), (29, .union 269 124), (82, .union 270 101),
  (67, .union 275 120), (9, .union 277 7), (76, .union 277 124), (47, .union 278 7), (35, .union 278 114),
  (131, .union 281 7), (25, .union 282 122), (27, .union 284 7), (2, .union 284 102), (29, .union 284 106),
  (88, .union 284 114), (18, .union 329 7), (15, .union 330 7), (33, .union 332 7), (18, .union 337 7),
  (15, .union 338 7), (33, .union 340 7), (79, .union 344 7), (104, .union 352 22), (58, .union 352 26),
  (75, .union 353 7), (1, .union 353 26), (73, .union 354 7), (90, .union 356 7), (136, .union 360 7),
  (136, .union 368 7), (11, .union 369 7), (29, .union 372 7), (86, .union 376 7), (30, .union 387 107),
  (7, .union 387 116), (14, .union 391 122), (55, .union 393 7), (67, .union 394 99), (118, .union 394 116),
  (20, .union 395 7), (51, .union 395 109), (32, .union 397 110), (188, .union 401 7), (176, .union 402 7),
  (60, .union 403 7), (8, .union 403 25), (203, .union 404 7), (20, .union 405 7), (89, .union 406 7),
  (1, .union 408 102), (149, .union 409 7), (27, .union 412 7), (13, .union 414 7), (148, .union 448 7),
  (14, .union 448 23), (50, .union 449 26), (25, .union 449 31), (73, .union 450 25), (90, .union 452 7),
  (136, .union 456 7), (136, .union 464 7), (86, .union 472 7), (194, .union 480 7), (81, .union 481 7),
  (7, .union 482 7), (71, .union 482 15), (43, .union 484 11), (56, .union 484 13), (156, .union 488 7),
  (156, .union 496 7), (92, .union 504 7), (21, .union 1031 410), (15, .union 1035 110), (52, .union 1035 407),
  (56, .union 1037 7), (9, .union 1037 389), (20, .union 1037 412), (82, .union 1038 412), (43, .union 1043 7),
  (19, .union 1043 387), (5, .union 1043 398), (85, .union 1045 408), (12, .union 1046 7), (69, .union 1046 390),
  (101, .union 1049 407), (30, .union 1049 408), (128, .union 1050 7), (1, .union 1051 407), (29, .union 1052 7),
  (116, .union 1052 407), (22, .union 1053 407), (19, .union 1054 407), (18, .union 1097 7), (15, .union 1098 7),
  (33, .union 1100 7), (18, .union 1105 7), (15, .union 1106 7), (33, .union 1108 7), (79, .union 1112 7),
  (148, .union 1120 7), (14, .union 1120 21), (76, .union 1121 22), (73, .union 1122 23), (90, .union 1124 7),
  (136, .union 1128 7), (136, .union 1136 7), (86, .union 1144 7), (5, .union 1285 7), (2, .union 1286 7),
  (52, .union 1289 7), (49, .union 1290 7), (66, .union 1292 7), (52, .union 1297 7), (49, .union 1298 7),
  (66, .union 1300 7), (113, .union 1304 7), (56, .union 1344 7), (57, .union 1376 7), (188, .union 1408 7),
  (2, .union 1409 7), (91, .union 1409 29), (16, .union 1409 31), (106, .union 1410 27), (88, .union 1412 13),
  (35, .union 1412 30), (170, .union 1416 7), (52, .union 1417 7), (49, .union 1418 7), (51, .union 1420 7),
  (19, .union 1420 26), (170, .union 1424 7), (33, .union 1425 7), (19, .union 1425 29), (49, .union 1426 7),
  (70, .union 1428 7), (127, .union 1432 7), (57, .union 1472 7), (16, .union 1504 13), (29, .union 1504 15),
  (13, .union 1504 27), (124, .union 1539 108), (25, .union 1541 105), (45, .union 1541 108), (72, .union 1541 405),
  (11, .union 1542 120), (119, .union 1542 396), (9, .union 1542 402), (14, .union 1543 115), (188, .union 1545 7),
  (185, .union 1546 7), (51, .union 1547 387), (20, .union 1547 408), (24, .union 1548 99), (16, .union 1548 115),
  (34, .union 1548 116), (120, .union 1548 389), (6, .union 1548 398), (3, .union 1548 403), (82, .union 1549 7),
  (10, .union 1549 116), (41, .union 1550 7), (48, .union 1550 408), (130, .union 1551 105), (51, .union 1551 117),
  (48, .union 1551 118), (65, .union 1551 122), (103, .union 1551 282), (1, .union 1551 283), (22, .union 1551 285),
  (8, .union 1553 26), (62, .union 1553 90), (101, .union 1553 407), (17, .union 1553 413), (60, .union 1554 397),
  (78, .union 1554 398), (47, .union 1554 408), (71, .union 1555 396), (18, .union 1556 77), (11, .union 1556 90),
  (19, .union 1556 286), (18, .union 1556 408), (55, .union 1557 393), (38, .union 1557 412), (75, .union 1558 7),
  (14, .union 1558 390), (249, .union 1560 407), (24, .union 1561 7), (125, .union 1561 410), (73, .union 1562 7),
  (73, .union 1562 393), (92, .union 1564 7), (13, .union 1564 389), (56, .union 1564 390), (6, .union 1564 393),
  (17, .union 1565 387), (13, .union 1566 396), (162, .union 1600 7), (74, .union 1601 21), (2, .union 1601 1556),
  (73, .union 1602 7), (3, .union 1604 7), (87, .union 1604 19), (136, .union 1608 7), (29, .union 1612 7),
  (136, .union 1616 7), (86, .union 1624 7), (180, .union 1632 14), (13, .union 1632 23), (81, .union 1633 7),
  (78, .union 1634 7), (99, .union 1636 7), (156, .union 1640 7), (156, .union 1648 7), (92, .union 1656 7),
  (188, .union 1792 7), (23, .union 1793 13), (86, .union 1793 28), (2, .union 1794 7), (3, .union 1794 11),
  (83, .union 1794 19), (19, .union 1794 1556), (28, .union 1796 21), (95, .union 1796 25), (170, .union 1800 7),
  (52, .union 1801 7), (29, .union 1802 7), (4, .union 1802 29), (15, .union 1802 1556), (70, .union 1804 7),
  (170, .union 1808 7), (52, .union 1809 7), (49, .union 1810 7), (51, .union 1812 7), (19, .union 1812 21),
  (127, .union 1816 7), (57, .union 1856 7), (1, .union 1888 22), (28, .union 1888 26), (29, .union 1888 30),
  (146, .union 1920 7), (81, .union 1920 11), (122, .union 1921 28), (17, .union 1922 11), (102, .union 1922 1556),
  (80, .union 1924 7), (47, .union 1924 21), (13, .union 1924 30), (197, .union 1928 7), (53, .union 1929 7),
  (48, .union 1930 7), (74, .union 1932 7), (197, .union 1936 7), (53, .union 1937 26), (48, .union 1938 30),
  (74, .union 1940 7), (141, .union 1944 7), (59, .union 1984 7), (60, .union 2016 7), (1100, .known 2047),
  (724, .known 2046), (718, .known 2045), (758, .known 2043), (866, .known 2039), (866, .known 2031),
  (1000, .known 2015), (1000, .known 1919), (1000, .known 1535), (82, .fixed 67 false), (95, .fixed 69 false),
  (93, .fixed 70 false), (131, .fixed 73 false), (129, .fixed 74 false), (143, .fixed 76 false), (131, .fixed 81 false),
  (129, .fixed 82 false), (143, .fixed 84 false), (179, .fixed 88 false), (108, .fixed 259 false), (121, .fixed 261 false),
  (119, .fixed 262 false), (157, .fixed 265 false), (155, .fixed 266 false), (169, .fixed 268 false), (157, .fixed 273 false),
  (155, .fixed 274 false), (169, .fixed 276 false), (205, .fixed 280 false), (108, .fixed 1027 false), (121, .fixed 1029 false),
  (119, .fixed 1030 false), (157, .fixed 1033 false), (155, .fixed 1034 false), (169, .fixed 1036 false), (157, .fixed 1041 false),
  (155, .fixed 1042 false), (169, .fixed 1044 false), (205, .fixed 1048 false), (176, .fixed 97 false), (174, .fixed 98 false),
  (187, .fixed 100 false), (223, .fixed 104 false), (223, .fixed 112 false), (202, .fixed 385 false), (200, .fixed 386 false),
  (213, .fixed 388 false), (249, .fixed 392 false), (249, .fixed 400 false), (202, .fixed 1537 false), (200, .fixed 1538 false),
  (213, .fixed 1540 false), (249, .fixed 1544 false), (249, .fixed 1552 false), (70, .fixed 321 false), (68, .fixed 322 false),
  (81, .fixed 324 false), (117, .fixed 328 false), (117, .fixed 336 false), (70, .fixed 1089 false), (68, .fixed 1090 false),
  (81, .fixed 1092 false), (117, .fixed 1096 false), (117, .fixed 1104 false), (96, .fixed 1281 false), (94, .fixed 1282 false),
  (107, .fixed 1284 false), (143, .fixed 1288 false), (143, .fixed 1296 false), (11007, .fixed 7 true)]

def eightTree5Node11 : ShapeUnsat 11 eightTree5Shape eightTree5Fix11 :=
  .leaf eightTree5Combo11 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix11
    eightTree5Combo11 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node11

end UnionClosedBoundary.FiniteMask
