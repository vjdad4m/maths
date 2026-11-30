import CardinalityElevenSevenTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree12Combo3 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (4, .score 2), (23, .score 4), (17, .score 6),
  (17, .score 8), (16, .score 10), (69, .union 67 19), (25, .union 67 25), (139, .union 69 19),
  (69, .union 88 7), (11, .union 88 29), (11, .union 88 30), (35, .union 89 19), (36, .union 90 19),
  (105, .union 92 19), (96, .union 97 19), (78, .union 97 26), (22, .union 98 28), (1, .union 98 31),
  (14, .union 99 27), (56, .union 99 29), (23, .union 100 29), (25, .union 101 31), (58, .union 102 19),
  (66, .union 102 27), (59, .union 102 29), (116, .union 103 19), (2, .union 103 26), (11, .union 112 21),
  (30, .union 114 25), (11, .union 116 22), (28, .union 259 97), (146, .union 261 19), (6, .union 261 21),
  (18, .union 261 25), (1, .union 261 121), (5, .union 262 22), (18, .union 262 26), (22, .union 262 69),
  (94, .union 262 101), (32, .union 262 122), (82, .union 263 25), (18, .union 263 70), (42, .union 280 19),
  (74, .union 280 70), (30, .union 281 19), (30, .union 282 19), (99, .union 284 19), (164, .union 352 19),
  (91, .union 353 19), (91, .union 354 19), (160, .union 356 19), (102, .union 385 19), (30, .union 385 28),
  (12, .union 385 67), (37, .union 385 70), (18, .union 386 22), (8, .union 386 28), (28, .union 386 88),
  (16, .union 386 116), (107, .union 387 30), (29, .union 387 124), (127, .union 388 19), (18, .union 389 21),
  (31, .union 389 112), (35, .union 389 113), (63, .union 390 101), (23, .union 390 325), (54, .union 391 19),
  (33, .union 391 70), (24, .union 391 121), (29, .union 400 112), (10, .union 401 99), (20, .union 401 100),
  (22, .union 404 26), (78, .union 408 19), (26, .union 409 19), (26, .union 410 19), (110, .union 412 19),
  (164, .union 448 19), (91, .union 449 19), (91, .union 450 19), (160, .union 452 19), (196, .union 480 19),
  (100, .union 481 19), (100, .union 482 19), (185, .union 484 19), (9, .union 1027 30), (69, .union 1027 116),
  (32, .union 1027 325), (17, .union 1027 385), (73, .union 1029 98), (81, .union 1029 386), (11, .union 1029 388),
  (17, .union 1029 389), (56, .union 1030 19), (54, .union 1030 71), (71, .union 1030 390), (72, .union 1031 19),
  (42, .union 1031 112), (9, .union 1045 402), (9, .union 1046 404), (15, .union 1048 67), (74, .union 1048 100),
  (39, .union 1048 389), (38, .union 1049 22), (7, .union 1049 404), (45, .union 1050 390), (114, .union 1052 19),
  (1, .union 1091 19), (70, .union 1093 19), (70, .union 1094 19), (11, .union 1104 19), (175, .union 1120 19),
  (80, .union 1121 19), (8, .union 1121 22), (17, .union 1121 31), (71, .union 1122 19), (35, .union 1122 26),
  (175, .union 1124 19), (74, .union 1125 19), (74, .union 1126 19), (64, .union 1285 19), (65, .union 1286 19),
  (7, .union 1296 19), (54, .union 1344 19), (56, .union 1376 19), (171, .union 1408 19), (62, .union 1409 19),
  (38, .union 1409 22), (100, .union 1410 19), (169, .union 1412 19), (96, .union 1413 19), (139, .union 1414 19),
  (56, .union 1472 19), (57, .union 1504 19), (85, .union 1537 19), (7, .union 1537 112), (29, .union 1537 386),
  (88, .union 1537 400), (13, .union 1538 69), (18, .union 1538 101), (114, .union 1538 388), (65, .union 1538 389),
  (45, .union 1539 120), (88, .union 1539 124), (17, .union 1539 259), (161, .union 1540 19), (65, .union 1540 28),
  (12, .union 1540 70), (6, .union 1540 114), (19, .union 1540 386), (56, .union 1541 326), (50, .union 1541 404),
  (57, .union 1541 453), (57, .union 1541 454), (121, .union 1542 100), (11, .union 1542 101), (8, .union 1542 116),
  (57, .union 1542 358), (22, .union 1542 402), (95, .union 1543 120), (33, .union 1543 259), (9, .union 1552 30),
  (62, .union 1552 98), (57, .union 1552 357), (10, .union 1553 28), (27, .union 1553 102), (8, .union 1553 121),
  (45, .union 1554 98), (19, .union 1556 100), (38, .union 1556 259), (57, .union 1556 408), (23, .union 1560 19),
  (51, .union 1560 71), (61, .union 1560 99), (3, .union 1560 390), (11, .union 1560 404), (43, .union 1561 19),
  (43, .union 1562 19), (193, .union 1564 19), (175, .union 1600 19), (3, .union 1601 7), (45, .union 1601 19),
  (44, .union 1601 23), (13, .union 1601 30), (106, .union 1602 19), (91, .union 1604 21), (10, .union 1604 22),
  (74, .union 1604 28), (74, .union 1605 19), (86, .union 1606 19), (210, .union 1632 19), (118, .union 1633 19),
  (63, .union 1634 7), (55, .union 1634 19), (202, .union 1636 19), (78, .union 1637 19), (200, .union 1638 19),
  (171, .union 1792 19), (100, .union 1793 19), (38, .union 1794 7), (62, .union 1794 19), (169, .union 1796 19),
  (68, .union 1797 19), (68, .union 1798 19), (56, .union 1856 19), (57, .union 1888 19), (205, .union 1920 19),
  (111, .union 1921 19), (36, .union 1922 7), (76, .union 1922 19), (196, .union 1924 19), (71, .union 1925 19),
  (204, .union 1926 19), (57, .union 1984 19), (58, .union 2016 19), (1100, .known 2047), (755, .known 2046),
  (756, .known 2045), (917, .known 2043), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919),
  (1000, .known 1535), (39, .fixed 81 false), (39, .fixed 82 false), (93, .fixed 84 false), (35, .fixed 273 false),
  (35, .fixed 274 false), (88, .fixed 276 false), (82, .fixed 321 false), (82, .fixed 322 false), (136, .fixed 324 false),
  (46, .fixed 1041 false), (46, .fixed 1042 false), (100, .fixed 1044 false), (93, .fixed 1089 false), (93, .fixed 1090 false),
  (147, .fixed 1092 false), (89, .fixed 1281 false), (89, .fixed 1282 false), (143, .fixed 1284 false), (8809, .fixed 19 true)]

def sevenTree12Node3 : ShapeUnsat 11 sevenTree12Shape sevenTree12Fix3 :=
  .leaf sevenTree12Combo3 (lpPass_from_elevenFast sevenTree12Shape (shapeKnown 11 sevenTree12Shape) sevenTree12Fix3
    sevenTree12Combo3 sevenTree12Slots sevenTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree12Node3

end UnionClosedBoundary.FiniteMask
