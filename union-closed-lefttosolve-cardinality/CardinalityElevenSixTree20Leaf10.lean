import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo10 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (28, .score 4), (18, .score 6),
  (9, .score 8), (9, .score 9), (9, .score 10), (108, .union 25 7), (95, .union 71 25),
  (7, .union 81 29), (13, .union 82 25), (13, .union 84 25), (54, .union 88 7), (20, .union 88 29),
  (3, .union 90 25), (3, .union 92 25), (200, .union 97 25), (140, .union 98 25), (8, .union 99 23),
  (13, .union 99 29), (140, .union 100 25), (71, .union 100 26), (180, .union 102 25), (105, .union 103 25),
  (8, .union 112 28), (13, .union 112 99), (3, .union 114 99), (3, .union 116 99), (8, .union 120 26),
  (131, .union 263 25), (5, .union 263 97), (1, .union 275 99), (71, .union 280 98), (6, .union 281 99),
  (16, .union 281 101), (33, .union 282 101), (53, .union 282 112), (86, .union 284 99), (89, .union 323 25),
  (97, .union 326 25), (4, .union 327 25), (91, .union 352 25), (47, .union 352 28), (21, .union 352 29),
  (15, .union 352 280), (58, .union 353 25), (31, .union 353 27), (75, .union 353 31), (174, .union 354 25),
  (98, .union 355 25), (174, .union 356 25), (98, .union 357 25), (107, .union 358 25), (124, .union 519 25),
  (9, .union 519 121), (94, .union 579 25), (94, .union 581 25), (102, .union 582 25), (117, .union 608 25),
  (54, .union 608 26), (25, .union 609 25), (18, .union 609 27), (18, .union 609 28), (42, .union 609 281),
  (178, .union 610 25), (104, .union 611 25), (178, .union 612 25), (104, .union 613 25), (113, .union 614 25),
  (133, .union 771 25), (133, .union 773 25), (1, .union 773 277), (179, .union 774 25), (6, .union 774 26),
  (111, .union 775 25), (31, .union 784 352), (7, .union 784 519), (39, .union 784 608), (1, .union 788 353),
  (6, .union 788 533), (9, .union 792 336), (14, .union 792 534), (6, .union 792 542), (145, .union 832 25),
  (88, .union 833 25), (95, .union 834 25), (95, .union 836 25), (172, .union 864 25), (96, .union 865 25),
  (105, .union 866 25), (105, .union 868 25), (126, .union 1031 25), (26, .union 1031 609), (5, .union 1043 1031),
  (5, .union 1045 7), (5, .union 1048 771), (5, .union 1048 773), (20, .union 1050 773), (9, .union 1052 278),
  (4, .union 1052 280), (4, .union 1054 280), (92, .union 1091 25), (92, .union 1093 25), (100, .union 1094 25),
  (11, .union 1104 25), (144, .union 1120 25), (64, .union 1120 28), (24, .union 1121 27), (24, .union 1121 29),
  (31, .union 1121 31), (44, .union 1121 280), (14, .union 1121 281), (177, .union 1122 25), (102, .union 1123 25),
  (177, .union 1124 25), (102, .union 1125 25), (111, .union 1126 25), (136, .union 1283 25), (9, .union 1283 1121),
  (136, .union 1285 25), (9, .union 1285 1121), (183, .union 1286 25), (109, .union 1287 25), (48, .union 1296 7),
  (15, .union 1296 30), (6, .union 1298 28), (78, .union 1304 30), (144, .union 1344 25), (9, .union 1346 609),
  (20, .union 1348 771), (45, .union 1348 1050), (3, .union 1376 538), (18, .union 1376 771), (17, .union 1376 773),
  (56, .union 1376 792), (77, .union 1376 1052), (54, .union 1377 536), (8, .union 1377 786), (32, .union 1377 1048),
  (97, .union 1378 1048), (6, .union 1378 1300), (43, .union 1380 519), (91, .union 1539 540), (12, .union 1539 1046),
  (2, .union 1539 1121), (60, .union 1539 1380), (6, .union 1541 531), (88, .union 1541 538), (2, .union 1541 600),
  (84, .union 1541 1346), (88, .union 1542 536), (2, .union 1542 624), (13, .union 1542 1296), (86, .union 1542 1345),
  (10, .union 1543 537), (82, .union 1543 1049), (13, .union 1543 1050), (10, .union 1543 1121), (7, .union 1552 537),
  (12, .union 1552 592), (24, .union 1552 1031), (31, .union 1552 1285), (5, .union 1552 1304), (3, .union 1553 1539),
  (11, .union 1554 1050), (11, .union 1556 1539), (42, .union 1560 263), (10, .union 1560 583), (8, .union 1560 1095),
  (29, .union 1560 1348), (13, .union 1562 25), (2, .union 1564 25), (148, .union 1600 25), (91, .union 1601 25),
  (99, .union 1602 25), (66, .union 1604 537), (2, .union 1604 1121), (31, .union 1604 1283), (176, .union 1632 25),
  (100, .union 1633 25), (109, .union 1634 25), (109, .union 1636 25), (138, .union 1792 25), (64, .union 1792 101),
  (11, .union 1792 609), (174, .union 1793 121), (182, .union 1794 25), (108, .union 1795 25), (182, .union 1796 25),
  (108, .union 1797 25), (117, .union 1798 25), (7, .union 1799 25), (5, .union 1808 26), (92, .union 1856 25),
  (102, .union 1888 25), (166, .union 1920 25), (12, .union 1920 27), (60, .union 1920 101), (21, .union 1920 609),
  (40, .union 1921 99), (72, .union 1921 120), (89, .union 1921 325), (211, .union 1922 25), (118, .union 1923 25),
  (211, .union 1924 25), (118, .union 1925 25), (129, .union 1926 25), (102, .union 1984 25), (111, .union 2016 25),
  (1100, .known 2047), (803, .known 2046), (821, .known 2045), (821, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (1000, .known 1919), (72, .fixed 273 false), (78, .fixed 274 false), (78, .fixed 276 false),
  (140, .fixed 321 false), (146, .fixed 322 false), (146, .fixed 324 false), (76, .fixed 529 false), (82, .fixed 530 false),
  (82, .fixed 532 false), (144, .fixed 577 false), (150, .fixed 578 false), (150, .fixed 580 false), (75, .fixed 1041 false),
  (81, .fixed 1042 false), (81, .fixed 1044 false), (143, .fixed 1089 false), (149, .fixed 1090 false), (149, .fixed 1092 false),
  (210, .fixed 259 false), (210, .fixed 261 false), (216, .fixed 262 false), (213, .fixed 515 false), (213, .fixed 517 false),
  (219, .fixed 518 false), (212, .fixed 1027 false), (212, .fixed 1029 false), (218, .fixed 1030 false), (209, .fixed 769 false),
  (215, .fixed 770 false), (215, .fixed 772 false), (207, .fixed 1281 false), (213, .fixed 1282 false), (213, .fixed 1284 false),
  (211, .fixed 1537 false), (217, .fixed 1538 false), (217, .fixed 1540 false), (77, .fixed 19 false), (77, .fixed 21 false),
  (83, .fixed 22 false), (145, .fixed 67 false), (145, .fixed 69 false), (151, .fixed 70 false), (9664, .fixed 25 true)]

def sixTree20Node10 : ShapeUnsat 11 sixTree20Shape sixTree20Fix10 :=
  .leaf sixTree20Combo10 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix10
    sixTree20Combo10 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node10

end UnionClosedBoundary.FiniteMask
