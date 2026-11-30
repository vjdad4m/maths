import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo8 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (27, .score 4), (19, .score 6),
  (11, .score 8), (11, .score 9), (10, .score 10), (8, .union 71 30), (26, .union 81 71),
  (26, .union 82 71), (26, .union 84 7), (20, .union 88 7), (56, .union 88 71), (19, .union 89 71),
  (19, .union 90 7), (88, .union 99 27), (35, .union 103 27), (119, .union 103 29), (23, .union 112 99),
  (5, .union 112 101), (48, .union 112 102), (19, .union 113 101), (19, .union 114 7), (19, .union 116 102),
  (64, .union 120 7), (59, .union 263 23), (19, .union 263 92), (20, .union 263 120), (21, .union 277 102),
  (3, .union 277 263), (24, .union 278 101), (88, .union 282 99), (18, .union 283 101), (88, .union 284 102),
  (18, .union 285 101), (18, .union 286 101), (100, .union 323 263), (100, .union 325 7), (51, .union 537 354),
  (40, .union 537 356), (26, .union 538 533), (12, .union 540 356), (53, .union 540 519), (14, .union 775 540),
  (100, .union 784 326), (232, .union 784 327), (165, .union 784 353), (114, .union 784 354), (111, .union 784 355),
  (114, .union 784 356), (111, .union 784 357), (111, .union 784 358), (141, .union 784 519), (26, .union 784 534),
  (21, .union 784 539), (21, .union 784 541), (21, .union 784 542), (102, .union 784 579), (102, .union 784 581),
  (102, .union 784 582), (116, .union 784 609), (167, .union 784 610), (114, .union 784 611), (167, .union 784 612),
  (114, .union 784 613), (114, .union 784 614), (102, .union 784 771), (102, .union 784 773), (76, .union 784 774),
  (83, .union 784 775), (14, .union 792 519), (26, .union 792 531), (114, .union 832 784), (67, .union 833 784),
  (67, .union 834 784), (67, .union 836 784), (61, .union 1031 31), (12, .union 1031 124), (81, .union 1031 281),
  (18, .union 1031 864), (8, .union 1052 1031), (90, .union 1091 774), (14, .union 1091 866), (71, .union 1093 868),
  (51, .union 1094 771), (6, .union 1104 1091), (5, .union 1121 29), (19, .union 1121 771), (75, .union 1121 1052),
  (18, .union 1122 30), (3, .union 1122 263), (70, .union 1122 773), (6, .union 1122 774), (23, .union 1122 775),
  (33, .union 1122 1045), (71, .union 1124 865), (67, .union 1124 1049), (29, .union 1124 1053), (57, .union 1125 866),
  (33, .union 1125 1043), (33, .union 1125 1046), (114, .union 1126 864), (8, .union 1283 281), (83, .union 1283 1050),
  (29, .union 1283 1051), (9, .union 1283 1122), (98, .union 1285 30), (12, .union 1285 121), (12, .union 1285 122),
  (15, .union 1285 1050), (29, .union 1285 1054), (9, .union 1285 1121), (24, .union 1286 275), (51, .union 1286 609),
  (31, .union 1286 1049), (29, .union 1286 1093), (35, .union 1286 1123), (9, .union 1286 1126), (40, .union 1287 1094),
  (88, .union 1287 1123), (10, .union 1296 1093), (50, .union 1296 1283), (63, .union 1304 1121), (34, .union 1344 1031),
  (15, .union 1344 1052), (74, .union 1346 784), (74, .union 1348 784), (139, .union 1376 784), (79, .union 1377 784),
  (79, .union 1378 784), (79, .union 1380 784), (181, .union 1539 784), (181, .union 1541 784), (173, .union 1542 784),
  (8, .union 1542 1345), (131, .union 1543 784), (62, .union 1552 1344), (19, .union 1560 1094), (43, .union 1560 1095),
  (3, .union 1560 1285), (121, .union 1600 784), (76, .union 1601 784), (76, .union 1602 784), (76, .union 1604 784),
  (141, .union 1632 784), (82, .union 1633 784), (82, .union 1634 784), (82, .union 1636 784), (159, .union 1792 784),
  (16, .union 1792 792), (134, .union 1793 784), (12, .union 1793 1122), (12, .union 1794 540), (134, .union 1794 784),
  (8, .union 1795 101), (80, .union 1795 784), (12, .union 1796 101), (134, .union 1796 784), (80, .union 1797 784),
  (8, .union 1797 1344), (88, .union 1798 784), (1, .union 1799 784), (23, .union 1808 102), (35, .union 1808 583),
  (66, .union 1808 1345), (41, .union 1856 784), (1, .union 1888 102), (38, .union 1888 784), (80, .union 1920 101),
  (65, .union 1920 538), (54, .union 1920 784), (4, .union 1920 1121), (8, .union 1920 1124), (167, .union 1921 784),
  (167, .union 1922 784), (95, .union 1923 784), (167, .union 1924 784), (95, .union 1925 784), (95, .union 1926 784),
  (39, .union 1984 784), (37, .union 2016 784), (1100, .known 2047), (848, .known 2046), (848, .known 2045),
  (848, .known 2043), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919), (80, .fixed 273 false),
  (80, .fixed 274 false), (80, .fixed 276 false), (139, .fixed 321 false), (139, .fixed 322 false), (139, .fixed 324 false),
  (82, .fixed 529 false), (82, .fixed 530 false), (82, .fixed 532 false), (141, .fixed 577 false), (141, .fixed 578 false),
  (141, .fixed 580 false), (87, .fixed 1041 false), (87, .fixed 1042 false), (87, .fixed 1044 false), (147, .fixed 1089 false),
  (147, .fixed 1090 false), (147, .fixed 1092 false), (221, .fixed 259 false), (221, .fixed 261 false), (221, .fixed 262 false),
  (223, .fixed 515 false), (223, .fixed 517 false), (223, .fixed 518 false), (228, .fixed 1027 false), (228, .fixed 1029 false),
  (228, .fixed 1030 false), (195, .fixed 769 false), (195, .fixed 770 false), (195, .fixed 772 false), (201, .fixed 1281 false),
  (201, .fixed 1282 false), (201, .fixed 1284 false), (203, .fixed 1537 false), (203, .fixed 1538 false), (203, .fixed 1540 false),
  (107, .fixed 19 false), (107, .fixed 21 false), (107, .fixed 22 false), (167, .fixed 67 false), (167, .fixed 69 false),
  (167, .fixed 70 false), (158, .fixed 25 false), (158, .fixed 26 false), (158, .fixed 28 false), (217, .fixed 97 false),
  (217, .fixed 98 false), (217, .fixed 100 false), (130, .fixed 280 false), (190, .fixed 352 false), (132, .fixed 536 false),
  (192, .fixed 608 false), (138, .fixed 1048 false), (197, .fixed 1120 false), (6745, .fixed 784 true)]

def sixTree20Node8 : ShapeUnsat 11 sixTree20Shape sixTree20Fix8 :=
  .leaf sixTree20Combo8 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix8
    sixTree20Combo8 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node8

end UnionClosedBoundary.FiniteMask
