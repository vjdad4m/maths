import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo12 : ShapeLPCombo 11 := [
  (14, .score 0), (6, .score 1), (6, .score 2), (18, .score 4), (17, .score 6),
  (17, .score 8), (15, .score 9), (7, .score 10), (85, .union 70 25), (8, .union 70 29),
  (9, .union 83 7), (9, .union 98 25), (28, .union 98 28), (4, .union 99 29), (119, .union 100 22),
  (43, .union 100 27), (9, .union 100 29), (68, .union 101 27), (29, .union 263 70), (80, .union 263 98),
  (140, .union 280 97), (67, .union 281 30), (26, .union 284 27), (64, .union 284 70), (15, .union 284 102),
  (6, .union 323 7), (20, .union 326 7), (72, .union 519 29), (53, .union 538 353), (11, .union 540 357),
  (18, .union 541 352), (22, .union 608 538), (26, .union 610 29), (130, .union 612 26), (2, .union 614 611),
  (134, .union 769 19), (132, .union 769 21), (20, .union 769 22), (100, .union 769 23), (30, .union 769 26),
  (21, .union 769 27), (203, .union 769 28), (46, .union 769 30), (111, .union 769 31), (141, .union 769 67),
  (135, .union 769 69), (109, .union 769 71), (63, .union 769 81), (116, .union 769 82), (116, .union 769 84),
  (76, .union 769 86), (161, .union 769 88), (67, .union 769 89), (135, .union 769 90), (135, .union 769 92),
  (82, .union 769 94), (164, .union 769 102), (122, .union 769 103), (161, .union 769 112), (67, .union 769 113),
  (135, .union 769 114), (135, .union 769 116), (202, .union 769 118), (193, .union 769 120), (71, .union 769 121),
  (153, .union 769 122), (153, .union 769 124), (116, .union 769 126), (9, .union 769 275), (9, .union 769 277),
  (76, .union 769 278), (135, .union 769 282), (82, .union 769 286), (12, .union 769 323), (18, .union 769 325),
  (65, .union 769 326), (45, .union 769 336), (44, .union 769 344), (144, .union 769 354), (144, .union 769 356),
  (44, .union 769 368), (21, .union 769 531), (24, .union 769 533), (91, .union 769 534), (120, .union 769 536),
  (18, .union 769 539), (100, .union 769 542), (100, .union 769 582), (56, .union 769 592), (58, .union 769 600),
  (82, .union 769 608), (20, .union 769 610), (26, .union 769 611), (18, .union 769 612), (29, .union 769 613),
  (38, .union 769 614), (58, .union 769 624), (60, .union 769 632), (93, .union 772 610), (56, .union 784 769),
  (17, .union 792 608), (21, .union 793 353), (5, .union 793 612), (63, .union 832 769), (58, .union 1031 608),
  (133, .union 1031 769), (91, .union 1043 769), (91, .union 1045 769), (158, .union 1046 769), (29, .union 1047 769),
  (217, .union 1048 769), (8, .union 1048 772), (88, .union 1049 774), (9, .union 1050 284), (207, .union 1050 769),
  (216, .union 1052 769), (67, .union 1053 769), (182, .union 1054 769), (25, .union 1055 769), (100, .union 1091 769),
  (100, .union 1093 769), (167, .union 1094 769), (40, .union 1095 769), (109, .union 1104 769), (67, .union 1106 769),
  (67, .union 1108 769), (125, .union 1112 769), (203, .union 1120 769), (225, .union 1122 769), (225, .union 1124 769),
  (32, .union 1125 769), (193, .union 1126 769), (38, .union 1127 769), (125, .union 1136 769), (142, .union 1144 769),
  (72, .union 1281 26), (31, .union 1281 614), (32, .union 1281 1125), (11, .union 1282 355), (33, .union 1282 581),
  (9, .union 1282 834), (9, .union 1282 836), (35, .union 1282 1049), (20, .union 1282 1121), (47, .union 1282 1125),
  (38, .union 1283 29), (59, .union 1283 352), (2, .union 1283 353), (2, .union 1284 21), (21, .union 1284 25),
  (111, .union 1284 1123), (65, .union 1285 25), (21, .union 1285 280), (15, .union 1285 1051), (91, .union 1286 609),
  (54, .union 1286 1121), (22, .union 1287 30), (18, .union 1287 610), (109, .union 1296 769), (67, .union 1298 769),
  (67, .union 1300 769), (125, .union 1304 7), (58, .union 1306 769), (71, .union 1308 769), (76, .union 1346 769),
  (76, .union 1348 769), (66, .union 1376 770), (41, .union 1376 792), (11, .union 1376 864), (82, .union 1378 769),
  (82, .union 1380 769), (33, .union 1537 614), (85, .union 1537 1051), (14, .union 1537 1344), (17, .union 1538 352),
  (2, .union 1538 531), (74, .union 1538 769), (58, .union 1538 1121), (46, .union 1538 1344), (115, .union 1539 540),
  (73, .union 1540 352), (33, .union 1540 579), (79, .union 1540 769), (13, .union 1540 1306), (52, .union 1541 536),
  (8, .union 1541 614), (28, .union 1541 1120), (26, .union 1541 1121), (70, .union 1542 358), (56, .union 1542 864),
  (56, .union 1542 1344), (58, .union 1543 769), (52, .union 1552 769), (68, .union 1552 770), (15, .union 1553 769),
  (82, .union 1554 769), (82, .union 1556 769), (55, .union 1560 102), (33, .union 1560 1053), (52, .union 1560 1284),
  (7, .union 1561 98), (89, .union 1562 769), (61, .union 1564 101), (5, .union 1564 833), (23, .union 1564 1286),
  (127, .union 1600 769), (24, .union 1601 769), (91, .union 1602 769), (91, .union 1604 769), (29, .union 1606 769),
  (82, .union 1632 537), (33, .union 1632 772), (12, .union 1632 774), (22, .union 1632 1282), (38, .union 1634 101),
  (32, .union 1634 769), (17, .union 1634 773), (14, .union 1634 1537), (52, .union 1636 519), (4, .union 1636 771),
  (26, .union 1636 1049), (18, .union 1636 1633), (25, .union 1638 769), (47, .union 1792 22), (6, .union 1792 69),
  (74, .union 1792 538), (24, .union 1793 358), (67, .union 1794 100), (23, .union 1794 540), (20, .union 1795 284),
  (91, .union 1796 30), (26, .union 1797 99), (7, .union 1798 70), (22, .union 1798 98), (35, .union 1799 97),
  (12, .union 1920 97), (138, .union 1920 99), (18, .union 1921 98), (75, .union 1922 98), (16, .union 1922 773),
  (9, .union 1922 1345), (51, .union 1924 7), (5, .union 1924 612), (28, .union 1924 771), (16, .union 1924 1376),
  (25, .union 1926 769), (1100, .known 2047), (707, .known 2046), (864, .known 2045), (864, .known 2043),
  (1000, .known 2039), (1000, .known 2015), (1000, .known 1919), (63, .fixed 273 false), (116, .fixed 274 false),
  (116, .fixed 276 false), (71, .fixed 321 false), (123, .fixed 322 false), (123, .fixed 324 false), (75, .fixed 529 false),
  (127, .fixed 530 false), (127, .fixed 532 false), (82, .fixed 577 false), (134, .fixed 578 false), (134, .fixed 580 false),
  (127, .fixed 1041 false), (179, .fixed 1042 false), (179, .fixed 1044 false), (134, .fixed 1089 false), (186, .fixed 1090 false),
  (186, .fixed 1092 false), (141, .fixed 259 false), (141, .fixed 261 false), (194, .fixed 262 false), (153, .fixed 515 false),
  (153, .fixed 517 false), (205, .fixed 518 false), (205, .fixed 1027 false), (205, .fixed 1029 false), (257, .fixed 1030 false),
  (10631, .fixed 769 true)]

def sixTree20Node12 : ShapeUnsat 11 sixTree20Shape sixTree20Fix12 :=
  .leaf sixTree20Combo12 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix12
    sixTree20Combo12 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node12

end UnionClosedBoundary.FiniteMask
