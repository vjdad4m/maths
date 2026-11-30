import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo13 : ShapeLPCombo 11 := [
  (15, .score 0), (8, .score 1), (6, .score 2), (4, .score 3), (6, .score 4),
  (31, .score 6), (15, .score 8), (15, .score 10), (59, .union 78 13), (27, .union 86 13),
  (8, .union 86 28), (59, .union 90 21), (76, .union 92 25), (203, .union 97 15), (197, .union 97 19),
  (163, .union 97 22), (207, .union 97 27), (103, .union 97 29), (76, .union 97 30), (173, .union 97 31),
  (31, .union 106 97), (11, .union 108 97), (18, .union 112 14), (104, .union 263 97), (128, .union 267 97),
  (145, .union 269 97), (204, .union 270 97), (77, .union 271 97), (104, .union 275 97), (121, .union 277 97),
  (179, .union 278 97), (47, .union 279 97), (145, .union 281 97), (204, .union 282 97), (77, .union 283 97),
  (220, .union 284 97), (97, .union 285 97), (169, .union 286 97), (21, .union 322 97), (34, .union 324 97),
  (53, .union 328 97), (34, .union 336 97), (23, .union 352 21), (46, .union 352 97), (8, .union 352 113),
  (12, .union 354 97), (29, .union 356 97), (54, .union 360 97), (29, .union 368 97), (192, .union 385 97),
  (50, .union 386 97), (50, .union 386 104), (74, .union 386 108), (64, .union 386 124), (15, .union 387 21),
  (145, .union 387 97), (26, .union 388 30), (44, .union 388 97), (10, .union 388 98), (26, .union 388 104),
  (61, .union 388 112), (83, .union 388 115), (1, .union 389 26), (127, .union 389 97), (31, .union 389 122),
  (211, .union 390 97), (24, .union 390 104), (116, .union 391 97), (180, .union 392 30), (17, .union 392 110),
  (19, .union 392 112), (50, .union 392 114), (5, .union 392 116), (4, .union 393 21), (6, .union 393 26),
  (135, .union 393 97), (157, .union 394 97), (103, .union 394 116), (129, .union 395 97), (17, .union 395 101),
  (97, .union 396 11), (4, .union 396 15), (91, .union 396 97), (44, .union 396 110), (40, .union 396 112),
  (166, .union 397 97), (238, .union 398 97), (183, .union 399 97), (112, .union 400 11), (109, .union 400 97),
  (7, .union 400 104), (23, .union 400 108), (116, .union 401 23), (61, .union 401 97), (211, .union 402 97),
  (24, .union 402 108), (116, .union 403 97), (6, .union 404 11), (198, .union 404 97), (32, .union 404 106),
  (15, .union 404 122), (100, .union 405 97), (36, .union 405 105), (208, .union 406 97), (176, .union 407 97),
  (185, .union 408 14), (91, .union 408 97), (166, .union 409 97), (238, .union 410 97), (199, .union 411 97),
  (258, .union 412 97), (110, .union 413 97), (582, .union 414 97), (78, .union 448 21), (12, .union 450 29),
  (29, .union 452 21), (54, .union 456 13), (29, .union 464 29), (86, .union 480 26), (16, .union 481 22),
  (4, .union 482 28), (25, .union 484 28), (15, .union 488 22), (39, .union 488 28), (25, .union 496 26),
  (103, .union 1031 97), (127, .union 1035 97), (144, .union 1037 97), (203, .union 1038 97), (75, .union 1039 97),
  (103, .union 1043 97), (120, .union 1045 97), (178, .union 1046 97), (45, .union 1047 97), (144, .union 1049 97),
  (203, .union 1050 97), (75, .union 1051 97), (220, .union 1052 97), (96, .union 1053 97), (168, .union 1054 97),
  (20, .union 1090 97), (33, .union 1092 97), (52, .union 1096 97), (33, .union 1104 97), (50, .union 1120 28),
  (3, .union 1120 105), (24, .union 1120 113), (11, .union 1122 97), (28, .union 1124 97), (53, .union 1128 97),
  (28, .union 1136 97), (87, .union 1281 97), (132, .union 1282 97), (24, .union 1283 97), (145, .union 1284 97),
  (41, .union 1285 97), (100, .union 1286 97), (165, .union 1288 97), (65, .union 1289 97), (124, .union 1290 97),
  (141, .union 1292 97), (72, .union 1294 97), (145, .union 1296 97), (41, .union 1297 97), (100, .union 1298 97),
  (116, .union 1300 97), (141, .union 1304 97), (72, .union 1306 97), (92, .union 1308 97), (189, .union 1408 97),
  (96, .union 1409 97), (1, .union 1409 105), (156, .union 1410 97), (18, .union 1411 97), (173, .union 1412 97),
  (39, .union 1413 97), (111, .union 1414 97), (197, .union 1416 97), (69, .union 1417 97), (140, .union 1418 97),
  (161, .union 1420 97), (173, .union 1424 97), (39, .union 1425 97), (111, .union 1426 97), (131, .union 1428 97),
  (161, .union 1432 97), (192, .union 1537 97), (196, .union 1538 97), (41, .union 1538 100), (43, .union 1539 13),
  (107, .union 1539 25), (9, .union 1539 29), (145, .union 1540 26), (34, .union 1540 97), (44, .union 1540 98),
  (27, .union 1540 104), (29, .union 1541 29), (138, .union 1541 97), (9, .union 1541 115), (21, .union 1542 28),
  (214, .union 1542 97), (114, .union 1543 97), (62, .union 1544 22), (67, .union 1544 102), (52, .union 1544 106),
  (41, .union 1544 114), (31, .union 1544 118), (16, .union 1544 120), (40, .union 1545 7), (24, .union 1545 14),
  (136, .union 1545 97), (143, .union 1546 97), (116, .union 1546 120), (144, .union 1547 97), (94, .union 1548 97),
  (71, .union 1548 98), (15, .union 1548 99), (44, .union 1548 115), (15, .union 1548 122), (18, .union 1548 124),
  (18, .union 1548 389), (165, .union 1549 97), (237, .union 1550 97), (187, .union 1551 97), (153, .union 1552 97),
  (63, .union 1552 100), (24, .union 1552 102), (11, .union 1552 104), (157, .union 1553 7), (19, .union 1553 97),
  (1, .union 1554 21), (214, .union 1554 97), (4, .union 1554 104), (15, .union 1554 105), (114, .union 1555 97),
  (244, .union 1556 97), (7, .union 1556 104), (56, .union 1557 97), (79, .union 1557 123), (207, .union 1558 97),
  (203, .union 1559 97), (225, .union 1560 97), (35, .union 1560 100), (16, .union 1560 101), (34, .union 1561 97),
  (75, .union 1561 111), (56, .union 1561 481), (237, .union 1562 97), (187, .union 1563 97), (257, .union 1564 97),
  (134, .union 1565 97), (417, .union 1566 97), (18, .union 1600 13), (46, .union 1600 25), (13, .union 1600 28),
  (11, .union 1602 29), (28, .union 1604 13), (53, .union 1608 28), (28, .union 1616 29), (23, .union 1632 14),
  (62, .union 1632 28), (67, .union 1633 23), (56, .union 1633 393), (3, .union 1634 28), (12, .union 1636 26),
  (11, .union 1636 28), (53, .union 1640 481), (23, .union 1648 14), (188, .union 1792 97), (1, .union 1792 105),
  (97, .union 1793 97), (156, .union 1794 97), (18, .union 1795 97), (173, .union 1796 97), (39, .union 1797 97),
  (111, .union 1798 97), (197, .union 1800 97), (69, .union 1801 97), (140, .union 1802 97), (161, .union 1804 97),
  (173, .union 1808 97), (39, .union 1809 97), (111, .union 1810 97), (131, .union 1812 97), (161, .union 1816 97),
  (229, .union 1920 97), (108, .union 1921 97), (179, .union 1922 97), (13, .union 1923 97), (200, .union 1924 97),
  (37, .union 1925 97), (122, .union 1926 97), (230, .union 1928 97), (72, .union 1929 97), (157, .union 1930 97),
  (181, .union 1932 97), (200, .union 1936 97), (37, .union 1937 97), (122, .union 1938 97), (146, .union 1940 97),
  (181, .union 1944 97), (1100, .known 2047), (692, .known 2046), (829, .known 2045), (869, .known 2043),
  (926, .known 2039), (869, .known 2031), (1000, .known 2015), (1000, .known 1919), (1000, .known 1535),
  (23, .fixed 67 false), (36, .fixed 69 false), (82, .fixed 70 false), (55, .fixed 73 false), (101, .fixed 74 false),
  (114, .fixed 76 false), (36, .fixed 81 false), (82, .fixed 82 false), (95, .fixed 84 false), (114, .fixed 88 false),
  (136, .fixed 259 false), (149, .fixed 261 false), (194, .fixed 262 false), (168, .fixed 265 false), (213, .fixed 266 false),
  (226, .fixed 268 false), (149, .fixed 273 false), (194, .fixed 274 false), (207, .fixed 276 false), (226, .fixed 280 false),
  (135, .fixed 1027 false), (148, .fixed 1029 false), (193, .fixed 1030 false), (167, .fixed 1033 false), (213, .fixed 1034 false),
  (226, .fixed 1036 false), (148, .fixed 1041 false), (193, .fixed 1042 false), (207, .fixed 1044 false), (226, .fixed 1048 false),
  (23119, .fixed 97 true)]

def eightTree5Node13 : ShapeUnsat 11 eightTree5Shape eightTree5Fix13 :=
  .leaf eightTree5Combo13 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix13
    eightTree5Combo13 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node13

end UnionClosedBoundary.FiniteMask
