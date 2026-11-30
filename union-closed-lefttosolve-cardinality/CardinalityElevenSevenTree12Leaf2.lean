import CardinalityElevenSevenTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree12Combo2 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (19, .score 4), (19, .score 6),
  (19, .score 8), (19, .score 10), (15, .union 85 7), (6, .union 91 30), (13, .union 92 7),
  (2, .union 97 26), (100, .union 99 30), (29, .union 101 27), (2, .union 114 92), (14, .union 263 97),
  (65, .union 263 113), (33, .union 263 116), (16, .union 281 97), (70, .union 281 99), (91, .union 352 7),
  (42, .union 352 28), (42, .union 353 114), (55, .union 354 28), (2, .union 385 27), (125, .union 385 88),
  (2, .union 386 97), (108, .union 387 101), (61, .union 387 120), (2, .union 388 98), (21, .union 388 113),
  (13, .union 388 116), (45, .union 389 120), (29, .union 390 89), (87, .union 390 122), (2, .union 390 353),
  (18, .union 391 97), (94, .union 391 121), (16, .union 391 124), (132, .union 400 100), (16, .union 401 100),
  (17, .union 408 31), (2, .union 410 30), (105, .union 448 7), (20, .union 448 25), (8, .union 448 404),
  (10, .union 449 412), (85, .union 450 412), (75, .union 484 408), (28, .union 1031 386), (86, .union 1031 452),
  (14, .union 1043 388), (15, .union 1045 390), (14, .union 1046 386), (63, .union 1048 100), (70, .union 1048 386),
  (12, .union 1049 385), (74, .union 1049 388), (85, .union 1050 388), (6, .union 1051 31), (84, .union 1052 402),
  (8, .union 1053 386), (14, .union 1091 389), (15, .union 1093 387), (82, .union 1120 28), (51, .union 1120 385),
  (86, .union 1121 409), (6, .union 1122 29), (6, .union 1123 31), (86, .union 1124 29), (8, .union 1125 390),
  (3, .union 1126 28), (14, .union 1283 30), (15, .union 1285 99), (14, .union 1286 31), (133, .union 1408 25),
  (86, .union 1409 102), (5, .union 1410 102), (80, .union 1410 284), (6, .union 1411 409), (86, .union 1412 71),
  (8, .union 1413 98), (6, .union 1414 98), (26, .union 1537 112), (73, .union 1537 280), (85, .union 1537 282),
  (6, .union 1537 284), (2, .union 1537 386), (4, .union 1537 410), (2, .union 1537 1054), (14, .union 1537 1094),
  (107, .union 1538 112), (61, .union 1538 280), (2, .union 1538 388), (40, .union 1538 449), (40, .union 1539 116),
  (129, .union 1539 389), (12, .union 1539 449), (2, .union 1539 1052), (25, .union 1540 449), (94, .union 1540 481),
  (92, .union 1540 482), (14, .union 1541 323), (29, .union 1541 354), (65, .union 1541 356), (78, .union 1541 1122),
  (15, .union 1542 277), (13, .union 1542 325), (157, .union 1542 480), (50, .union 1543 98), (6, .union 1543 358),
  (65, .union 1543 408), (8, .union 1543 453), (119, .union 1552 97), (28, .union 1553 71), (58, .union 1553 103),
  (10, .union 1554 7), (2, .union 1554 27), (2, .union 1554 28), (71, .union 1554 92), (6, .union 1555 98),
  (78, .union 1556 27), (8, .union 1556 357), (8, .union 1557 385), (6, .union 1558 454), (47, .union 1560 23),
  (70, .union 1560 103), (21, .union 1560 356), (19, .union 1560 484), (94, .union 1561 102), (89, .union 1562 98),
  (1, .union 1562 1556), (8, .union 1564 88), (86, .union 1564 386), (58, .union 1600 25), (34, .union 1600 26),
  (27, .union 1600 28), (14, .union 1600 1552), (14, .union 1601 326), (70, .union 1601 401), (2, .union 1601 409),
  (40, .union 1602 114), (44, .union 1602 390), (6, .union 1603 122), (78, .union 1604 124), (6, .union 1604 283),
  (2, .union 1604 1126), (8, .union 1605 404), (6, .union 1606 115), (86, .union 1632 26), (57, .union 1632 89),
  (6, .union 1632 286), (6, .union 1632 406), (2, .union 1632 1539), (68, .union 1633 23), (6, .union 1633 451),
  (6, .union 1634 118), (13, .union 1634 385), (70, .union 1634 404), (3, .union 1634 1562), (85, .union 1636 90),
  (8, .union 1636 93), (2, .union 1636 353), (87, .union 1792 26), (40, .union 1792 97), (1, .union 1792 400),
  (6, .union 1792 403), (86, .union 1793 31), (64, .union 1794 30), (21, .union 1794 1633), (6, .union 1795 355),
  (86, .union 1796 410), (8, .union 1797 405), (2, .union 1798 263), (4, .union 1798 1054), (14, .union 1920 83),
  (14, .union 1920 86), (8, .union 1920 117), (51, .union 1920 120), (14, .union 1920 275), (14, .union 1920 278),
  (3, .union 1920 325), (40, .union 1920 353), (45, .union 1921 98), (50, .union 1921 101), (74, .union 1922 27),
  (6, .union 1922 94), (5, .union 1922 98), (8, .union 1922 285), (94, .union 1924 29), (1100, .known 2047),
  (835, .known 2046), (831, .known 2045), (835, .known 2043), (1000, .known 2039), (1000, .known 2015),
  (1000, .known 1919), (1000, .known 1535), (78, .fixed 81 false), (77, .fixed 82 false), (78, .fixed 84 false),
  (78, .fixed 273 false), (77, .fixed 274 false), (78, .fixed 276 false), (78, .fixed 321 false), (77, .fixed 322 false),
  (78, .fixed 324 false), (78, .fixed 1041 false), (77, .fixed 1042 false), (78, .fixed 1044 false), (78, .fixed 1089 false),
  (77, .fixed 1090 false), (78, .fixed 1092 false), (78, .fixed 1281 false), (77, .fixed 1282 false), (78, .fixed 1284 false),
  (155, .fixed 19 false), (156, .fixed 21 false), (155, .fixed 22 false), (155, .fixed 67 false), (156, .fixed 69 false),
  (155, .fixed 70 false), (155, .fixed 259 false), (156, .fixed 261 false), (155, .fixed 262 false), (155, .fixed 1027 false),
  (156, .fixed 1029 false), (155, .fixed 1030 false)]

def sevenTree12Node2 : ShapeUnsat 11 sevenTree12Shape sevenTree12Fix2 :=
  .leaf sevenTree12Combo2 (lpPass_from_elevenFast sevenTree12Shape (shapeKnown 11 sevenTree12Shape) sevenTree12Fix2
    sevenTree12Combo2 sevenTree12Slots sevenTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree12Node2

end UnionClosedBoundary.FiniteMask
