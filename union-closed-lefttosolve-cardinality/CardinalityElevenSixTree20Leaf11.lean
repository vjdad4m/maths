import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo11 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (8, .score 2), (27, .score 4), (19, .score 6),
  (9, .score 8), (9, .score 9), (9, .score 10), (129, .union 67 19), (116, .union 69 19),
  (89, .union 70 19), (56, .union 70 22), (11, .union 81 28), (40, .union 83 28), (1, .union 84 21),
  (7, .union 84 22), (11, .union 84 82), (77, .union 88 19), (10, .union 92 19), (115, .union 97 19),
  (11, .union 97 25), (17, .union 99 27), (111, .union 100 19), (100, .union 100 28), (45, .union 101 19),
  (95, .union 102 29), (96, .union 103 19), (43, .union 112 27), (10, .union 116 27), (85, .union 120 19),
  (192, .union 124 19), (164, .union 263 19), (8, .union 263 67), (1, .union 277 98), (63, .union 279 97),
  (143, .union 280 98), (23, .union 281 7), (14, .union 281 97), (47, .union 281 102), (14, .union 282 99),
  (95, .union 284 19), (2, .union 285 19), (2, .union 286 19), (77, .union 323 19), (87, .union 325 19),
  (87, .union 326 19), (105, .union 352 19), (2, .union 352 26), (162, .union 353 19), (18, .union 355 7),
  (7, .union 355 27), (71, .union 356 282), (96, .union 357 19), (10, .union 358 23), (137, .union 519 19),
  (6, .union 531 356), (43, .union 535 99), (47, .union 536 352), (83, .union 579 19), (94, .union 581 19),
  (94, .union 582 19), (207, .union 608 19), (34, .union 609 30), (50, .union 610 19), (105, .union 610 26),
  (6, .union 611 278), (178, .union 612 19), (103, .union 613 19), (103, .union 614 19), (6, .union 624 358),
  (107, .union 771 19), (41, .union 771 536), (159, .union 773 354), (139, .union 774 19), (5, .union 774 27),
  (103, .union 775 19), (49, .union 784 352), (14, .union 784 609), (19, .union 784 773), (6, .union 785 592),
  (142, .union 832 19), (83, .union 833 19), (83, .union 834 19), (94, .union 836 19), (132, .union 864 25),
  (91, .union 865 19), (91, .union 866 19), (174, .union 1031 19), (5, .union 1031 771), (6, .union 1043 609),
  (17, .union 1045 19), (43, .union 1047 98), (10, .union 1047 592), (43, .union 1047 609), (61, .union 1049 609),
  (101, .union 1052 19), (9, .union 1053 19), (9, .union 1054 19), (83, .union 1091 19), (94, .union 1093 19),
  (94, .union 1094 19), (16, .union 1104 19), (9, .union 1120 7), (182, .union 1120 19), (17, .union 1120 1046),
  (76, .union 1121 19), (36, .union 1121 26), (2, .union 1121 31), (34, .union 1121 774), (20, .union 1121 1050),
  (11, .union 1122 22), (178, .union 1124 19), (103, .union 1125 19), (103, .union 1126 19), (107, .union 1283 19),
  (61, .union 1283 30), (58, .union 1285 355), (120, .union 1285 1048), (139, .union 1286 19), (9, .union 1286 609),
  (30, .union 1286 1049), (103, .union 1287 19), (82, .union 1296 21), (2, .union 1297 21), (4, .union 1297 277),
  (11, .union 1300 22), (6, .union 1300 277), (91, .union 1304 19), (131, .union 1344 7), (77, .union 1346 537),
  (6, .union 1346 1136), (11, .union 1348 336), (83, .union 1348 611), (41, .union 1376 519), (17, .union 1376 534),
  (17, .union 1376 788), (20, .union 1376 1123), (15, .union 1377 771), (81, .union 1378 868), (17, .union 1380 533),
  (22, .union 1380 540), (6, .union 1380 1112), (95, .union 1539 356), (79, .union 1539 540), (2, .union 1541 354),
  (91, .union 1541 538), (9, .union 1541 542), (6, .union 1541 600), (76, .union 1541 1122), (59, .union 1542 536),
  (31, .union 1542 792), (23, .union 1542 1048), (71, .union 1542 1123), (9, .union 1543 541), (9, .union 1543 796),
  (71, .union 1543 1050), (6, .union 1543 1298), (10, .union 1543 1378), (81, .union 1552 1122), (6, .union 1552 1543),
  (13, .union 1553 864), (13, .union 1554 1377), (23, .union 1556 1345), (24, .union 1560 864), (74, .union 1560 1376),
  (4, .union 1561 19), (4, .union 1562 19), (17, .union 1564 19), (147, .union 1600 19), (90, .union 1601 19),
  (90, .union 1602 19), (14, .union 1604 537), (2, .union 1604 611), (9, .union 1604 1308), (174, .union 1632 19),
  (98, .union 1633 19), (98, .union 1634 19), (111, .union 1636 19), (212, .union 1792 19), (28, .union 1793 19),
  (88, .union 1793 99), (58, .union 1793 1380), (2, .union 1794 27), (29, .union 1794 69), (15, .union 1794 98),
  (5, .union 1794 278), (60, .union 1794 1345), (63, .union 1794 1377), (9, .union 1795 19), (30, .union 1795 102),
  (60, .union 1795 792), (185, .union 1796 19), (111, .union 1797 19), (111, .union 1798 19), (5, .union 1799 19),
  (13, .union 1808 610), (4, .union 1816 19), (90, .union 1856 19), (98, .union 1888 19), (87, .union 1920 71),
  (127, .union 1920 101), (34, .union 1920 112), (6, .union 1920 786), (4, .union 1920 1048), (29, .union 1921 7),
  (70, .union 1921 19), (1, .union 1921 98), (79, .union 1921 358), (22, .union 1921 868), (202, .union 1922 19),
  (22, .union 1923 19), (10, .union 1923 1344), (75, .union 1923 1604), (215, .union 1924 19), (122, .union 1925 19),
  (122, .union 1926 19), (21, .union 1927 19), (4, .union 1936 83), (98, .union 1984 19), (107, .union 2016 19),
  (1100, .known 2047), (803, .known 2046), (803, .known 2045), (827, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (1000, .known 1919), (77, .fixed 273 false), (77, .fixed 274 false), (85, .fixed 276 false),
  (137, .fixed 321 false), (137, .fixed 322 false), (145, .fixed 324 false), (82, .fixed 529 false), (82, .fixed 530 false),
  (90, .fixed 532 false), (142, .fixed 577 false), (142, .fixed 578 false), (150, .fixed 580 false), (82, .fixed 1041 false),
  (82, .fixed 1042 false), (90, .fixed 1044 false), (142, .fixed 1089 false), (142, .fixed 1090 false), (150, .fixed 1092 false),
  (203, .fixed 259 false), (211, .fixed 261 false), (211, .fixed 262 false), (207, .fixed 515 false), (216, .fixed 517 false),
  (216, .fixed 518 false), (207, .fixed 1027 false), (216, .fixed 1029 false), (216, .fixed 1030 false), (207, .fixed 769 false),
  (207, .fixed 770 false), (216, .fixed 772 false), (207, .fixed 1281 false), (207, .fixed 1282 false), (216, .fixed 1284 false),
  (212, .fixed 1537 false), (212, .fixed 1538 false), (221, .fixed 1540 false), (8193, .fixed 19 true)]

def sixTree20Node11 : ShapeUnsat 11 sixTree20Shape sixTree20Fix11 :=
  .leaf sixTree20Combo11 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix11
    sixTree20Combo11 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node11

end UnionClosedBoundary.FiniteMask
