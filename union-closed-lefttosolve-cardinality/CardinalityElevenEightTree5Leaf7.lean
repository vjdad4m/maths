import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Combo7 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (19, .score 6), (19, .score 8), (19, .score 10), (19, .union 79 31), (19, .union 87 27),
  (64, .union 101 31), (6, .union 102 93), (47, .union 114 15), (14, .union 283 119), (6, .union 283 123),
  (75, .union 356 30), (33, .union 387 107), (78, .union 389 107), (90, .union 390 110), (53, .union 391 116),
  (58, .union 391 124), (122, .union 394 116), (53, .union 396 368), (17, .union 398 102), (8, .union 398 108),
  (72, .union 398 122), (25, .union 401 31), (75, .union 401 360), (22, .union 402 353), (78, .union 402 397),
  (175, .union 408 99), (36, .union 410 353), (75, .union 410 354), (14, .union 411 126), (14, .union 414 407),
  (27, .union 449 29), (75, .union 450 27), (75, .union 452 401), (75, .union 456 402), (43, .union 464 23),
  (25, .union 480 23), (125, .union 480 30), (22, .union 481 368), (58, .union 481 396), (81, .union 482 393),
  (81, .union 484 393), (24, .union 488 29), (17, .union 488 353), (18, .union 488 404), (22, .union 488 464),
  (81, .union 496 29), (39, .union 1121 403), (6, .union 1121 1053), (19, .union 1121 1054), (75, .union 1122 404),
  (64, .union 1124 404), (11, .union 1124 1121), (43, .union 1128 396), (10, .union 1128 464), (56, .union 1136 389),
  (19, .union 1136 1039), (75, .union 1409 23), (75, .union 1412 108), (53, .union 1416 124), (75, .union 1424 15),
  (64, .union 1539 108), (111, .union 1539 121), (100, .union 1541 106), (75, .union 1541 113), (22, .union 1542 113),
  (142, .union 1542 387), (38, .union 1543 394), (26, .union 1543 409), (90, .union 1545 115), (85, .union 1545 390),
  (42, .union 1546 389), (15, .union 1546 394), (111, .union 1546 405), (8, .union 1546 1410), (111, .union 1548 395),
  (14, .union 1548 398), (50, .union 1548 403), (111, .union 1549 406), (26, .union 1550 23), (85, .union 1550 409),
  (14, .union 1551 108), (19, .union 1553 286), (111, .union 1554 109), (21, .union 1554 110), (21, .union 1554 115),
  (111, .union 1555 412), (39, .union 1557 113), (14, .union 1557 125), (21, .union 1557 396), (18, .union 1557 404),
  (19, .union 1557 1051), (33, .union 1558 113), (64, .union 1558 120), (14, .union 1558 1053), (14, .union 1559 285),
  (14, .union 1560 413), (22, .union 1560 1128), (67, .union 1560 1410), (22, .union 1560 1416), (47, .union 1560 1543),
  (6, .union 1561 113), (106, .union 1561 114), (111, .union 1562 120), (14, .union 1563 101), (10, .union 1564 23),
  (67, .union 1564 101), (33, .union 1564 397), (14, .union 1565 403), (14, .union 1566 93), (20, .union 1601 23),
  (44, .union 1601 29), (11, .union 1601 1553), (44, .union 1602 27), (19, .union 1602 1047), (61, .union 1604 27),
  (3, .union 1604 1560), (11, .union 1604 1602), (14, .union 1608 111), (8, .union 1608 123), (5, .union 1608 403),
  (48, .union 1608 449), (75, .union 1616 102), (22, .union 1632 102), (11, .union 1632 103), (25, .union 1632 118),
  (92, .union 1632 1547), (14, .union 1633 393), (22, .union 1633 1553), (44, .union 1633 1556), (67, .union 1634 105),
  (14, .union 1634 108), (19, .union 1636 94), (61, .union 1636 105), (81, .union 1640 117), (22, .union 1648 114),
  (58, .union 1648 118), (45, .union 1793 15), (30, .union 1793 101), (75, .union 1794 103), (33, .union 1796 31),
  (11, .union 1796 1542), (19, .union 1796 1547), (11, .union 1796 1556), (36, .union 1800 1553), (39, .union 1800 1556),
  (19, .union 1808 91), (56, .union 1808 102), (33, .union 1920 15), (31, .union 1920 117), (19, .union 1920 271),
  (19, .union 1920 279), (3, .union 1920 403), (22, .union 1920 1554), (22, .union 1920 1556), (22, .union 1921 1553),
  (58, .union 1921 1556), (8, .union 1922 29), (25, .union 1922 103), (47, .union 1922 105), (17, .union 1924 29),
  (64, .union 1924 1553), (75, .union 1928 106), (6, .union 1928 285), (28, .union 1936 118), (39, .union 1936 122),
  (14, .union 1936 399), (1100, .known 2047), (825, .known 2046), (825, .known 2045), (825, .known 2043),
  (825, .known 2039), (825, .known 2031), (1000, .known 2015), (1000, .known 1919), (1000, .known 1535),
  (147, .fixed 67 false), (147, .fixed 69 false), (147, .fixed 70 false), (147, .fixed 73 false), (147, .fixed 74 false),
  (147, .fixed 76 false), (147, .fixed 81 false), (147, .fixed 82 false), (147, .fixed 84 false), (147, .fixed 88 false),
  (147, .fixed 259 false), (147, .fixed 261 false), (147, .fixed 262 false), (147, .fixed 265 false), (147, .fixed 266 false),
  (147, .fixed 268 false), (147, .fixed 273 false), (147, .fixed 274 false), (147, .fixed 276 false), (147, .fixed 280 false),
  (147, .fixed 1027 false), (147, .fixed 1029 false), (147, .fixed 1030 false), (147, .fixed 1033 false), (147, .fixed 1034 false),
  (147, .fixed 1036 false), (147, .fixed 1041 false), (147, .fixed 1042 false), (147, .fixed 1044 false), (147, .fixed 1048 false),
  (206, .fixed 97 false), (206, .fixed 98 false), (206, .fixed 100 false), (206, .fixed 104 false), (206, .fixed 112 false),
  (206, .fixed 385 false), (206, .fixed 386 false), (206, .fixed 388 false), (206, .fixed 392 false), (206, .fixed 400 false),
  (206, .fixed 1537 false), (206, .fixed 1538 false), (206, .fixed 1540 false), (206, .fixed 1544 false), (206, .fixed 1552 false),
  (69, .fixed 321 false), (69, .fixed 322 false), (69, .fixed 324 false), (69, .fixed 328 false), (69, .fixed 336 false),
  (69, .fixed 1089 false), (69, .fixed 1090 false), (69, .fixed 1092 false), (69, .fixed 1096 false), (69, .fixed 1104 false),
  (69, .fixed 1281 false), (69, .fixed 1282 false), (69, .fixed 1284 false), (69, .fixed 1288 false), (69, .fixed 1296 false),
  (225, .fixed 7 false), (225, .fixed 11 false), (225, .fixed 13 false), (225, .fixed 14 false), (225, .fixed 19 false),
  (225, .fixed 21 false), (225, .fixed 22 false), (225, .fixed 25 false), (225, .fixed 26 false), (225, .fixed 28 false),
  (128, .fixed 352 false), (128, .fixed 448 false), (128, .fixed 1120 false), (128, .fixed 1408 false), (128, .fixed 1600 false),
  (128, .fixed 1792 false), (100, .fixed 71 false), (100, .fixed 75 false), (100, .fixed 77 false), (100, .fixed 78 false),
  (100, .fixed 83 false), (100, .fixed 85 false), (100, .fixed 86 false), (100, .fixed 89 false), (100, .fixed 90 false),
  (100, .fixed 92 false), (100, .fixed 263 false), (100, .fixed 267 false), (100, .fixed 269 false), (100, .fixed 270 false),
  (100, .fixed 275 false), (100, .fixed 277 false), (100, .fixed 278 false), (100, .fixed 281 false), (100, .fixed 282 false),
  (100, .fixed 284 false), (100, .fixed 1031 false), (100, .fixed 1035 false), (100, .fixed 1037 false), (100, .fixed 1038 false),
  (100, .fixed 1043 false), (100, .fixed 1045 false), (100, .fixed 1046 false), (100, .fixed 1049 false), (100, .fixed 1050 false),
  (100, .fixed 1052 false)]

def eightTree5Node7 : ShapeUnsat 11 eightTree5Shape eightTree5Fix7 :=
  .leaf eightTree5Combo7 (lpPass_from_elevenFast eightTree5Shape (shapeKnown 11 eightTree5Shape) eightTree5Fix7
    eightTree5Combo7 eightTree5Slots eightTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree5Node7

end UnionClosedBoundary.FiniteMask
