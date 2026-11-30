import CardinalityElevenSevenTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree12Combo4 : ShapeLPCombo 11 := [
  (8, .score 0), (7, .score 1), (7, .score 2), (24, .score 4), (24, .score 6),
  (16, .score 8), (14, .score 10), (64, .union 67 19), (19, .union 67 26), (64, .union 69 21),
  (29, .union 81 22), (38, .union 81 23), (146, .union 81 30), (100, .union 81 31), (96, .union 81 70),
  (61, .union 88 27), (5, .union 88 29), (9, .union 90 81), (9, .union 92 81), (78, .union 97 26),
  (89, .union 98 81), (44, .union 99 95), (3, .union 100 22), (77, .union 100 29), (106, .union 100 81),
  (83, .union 101 27), (44, .union 102 22), (102, .union 102 81), (18, .union 102 84), (100, .union 103 81),
  (37, .union 112 29), (9, .union 114 70), (31, .union 259 28), (74, .union 261 26), (21, .union 261 71),
  (28, .union 261 112), (61, .union 262 69), (98, .union 262 97), (42, .union 263 21), (8, .union 263 101),
  (70, .union 263 120), (7, .union 274 27), (18, .union 274 263), (21, .union 276 7), (96, .union 280 98),
  (7, .union 280 261), (17, .union 281 117), (76, .union 282 99), (63, .union 324 25), (7, .union 353 324),
  (76, .union 354 28), (31, .union 385 71), (196, .union 385 81), (183, .union 386 81), (146, .union 387 81),
  (3, .union 387 325), (135, .union 388 81), (18, .union 388 82), (194, .union 389 81), (231, .union 390 81),
  (182, .union 391 81), (43, .union 400 352), (4, .union 401 19), (76, .union 402 7), (18, .union 409 386),
  (7, .union 448 389), (42, .union 448 400), (63, .union 449 410), (7, .union 450 387), (28, .union 480 412),
  (67, .union 481 7), (60, .union 482 401), (79, .union 484 28), (3, .union 484 408), (197, .union 1027 81),
  (197, .union 1029 81), (207, .union 1030 81), (179, .union 1031 81), (68, .union 1041 448), (24, .union 1043 408),
  (56, .union 1044 7), (17, .union 1044 389), (24, .union 1045 386), (24, .union 1046 408), (9, .union 1048 116),
  (63, .union 1048 356), (22, .union 1049 482), (13, .union 1050 356), (18, .union 1051 410), (18, .union 1053 7),
  (32, .union 1089 400), (74, .union 1090 352), (13, .union 1090 1044), (87, .union 1092 25), (2, .union 1094 7),
  (34, .union 1094 387), (84, .union 1120 388), (76, .union 1121 404), (9, .union 1121 452), (76, .union 1122 408),
  (21, .union 1122 452), (46, .union 1124 67), (51, .union 1124 1049), (15, .union 1125 29), (129, .union 1281 81),
  (138, .union 1282 81), (91, .union 1283 81), (138, .union 1284 81), (91, .union 1285 81), (103, .union 1286 81),
  (18, .union 1296 30), (9, .union 1304 1041), (14, .union 1344 261), (4, .union 1408 69), (19, .union 1408 281),
  (27, .union 1409 25), (17, .union 1409 29), (10, .union 1409 99), (97, .union 1409 1052), (60, .union 1410 101),
  (49, .union 1410 276), (17, .union 1410 409), (37, .union 1410 1120), (54, .union 1411 412), (46, .union 1411 452),
  (61, .union 1412 273), (28, .union 1412 281), (11, .union 1412 1049), (33, .union 1412 1054), (12, .union 1412 1120),
  (53, .union 1413 23), (21, .union 1413 99), (13, .union 1413 280), (2, .union 1414 450), (80, .union 1414 1042),
  (24, .union 1414 1093), (9, .union 1414 1376), (9, .union 1424 262), (9, .union 1472 262), (62, .union 1537 22),
  (34, .union 1537 70), (108, .union 1537 480), (6, .union 1537 1042), (33, .union 1537 1126), (14, .union 1538 26),
  (45, .union 1538 274), (61, .union 1538 321), (70, .union 1538 322), (61, .union 1538 1048), (4, .union 1538 1344),
  (143, .union 1539 259), (67, .union 1539 450), (12, .union 1539 1046), (23, .union 1540 21), (45, .union 1540 1089),
  (24, .union 1540 1091), (162, .union 1540 1408), (76, .union 1541 284), (15, .union 1541 326), (56, .union 1541 353),
  (8, .union 1541 358), (84, .union 1541 1050), (252, .union 1542 81), (189, .union 1543 81), (18, .union 1543 1123),
  (76, .union 1552 81), (85, .union 1553 81), (97, .union 1554 81), (25, .union 1555 81), (97, .union 1556 81),
  (41, .union 1557 81), (12, .union 1558 81), (3, .union 1558 275), (19, .union 1558 1412), (10, .union 1560 7),
  (119, .union 1560 81), (20, .union 1560 263), (9, .union 1560 408), (92, .union 1561 81), (352, .union 1562 81),
  (13, .union 1563 1413), (107, .union 1564 81), (13, .union 1565 261), (7, .union 1566 259), (24, .union 1566 261),
  (61, .union 1600 19), (10, .union 1600 81), (3, .union 1600 277), (1, .union 1600 1044), (58, .union 1600 1552),
  (15, .union 1601 278), (3, .union 1601 323), (27, .union 1601 387), (32, .union 1601 409), (8, .union 1601 454),
  (97, .union 1602 81), (18, .union 1603 81), (97, .union 1604 81), (63, .union 1605 81), (1, .union 1606 262),
  (8, .union 1606 286), (8, .union 1606 406), (17, .union 1606 1539), (39, .union 1632 71), (119, .union 1632 81),
  (92, .union 1633 81), (107, .union 1634 81), (13, .union 1635 262), (107, .union 1636 81), (13, .union 1637 386),
  (1, .union 1638 387), (3, .union 1638 1125), (26, .union 1638 1287), (186, .union 1792 81), (151, .union 1793 81),
  (164, .union 1794 81), (243, .union 1795 81), (164, .union 1796 81), (100, .union 1797 81), (115, .union 1798 81),
  (9, .union 1808 81), (9, .union 1856 81), (224, .union 1920 81), (174, .union 1921 81), (189, .union 1922 81),
  (109, .union 1923 81), (351, .union 1924 81), (109, .union 1925 81), (127, .union 1926 81), (1100, .known 2047),
  (830, .known 2046), (859, .known 2045), (859, .known 2043), (1000, .known 2039), (1000, .known 2015),
  (1000, .known 1919), (1000, .known 1535), (8231, .fixed 81 true)]

def sevenTree12Node4 : ShapeUnsat 11 sevenTree12Shape sevenTree12Fix4 :=
  .leaf sevenTree12Combo4 (lpPass_from_elevenFast sevenTree12Shape (shapeKnown 11 sevenTree12Shape) sevenTree12Fix4
    sevenTree12Combo4 sevenTree12Slots sevenTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree12Node4

end UnionClosedBoundary.FiniteMask
