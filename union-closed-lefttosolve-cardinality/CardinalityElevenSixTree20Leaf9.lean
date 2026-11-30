import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo9 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (29, .score 4), (18, .score 6),
  (12, .score 8), (9, .score 9), (9, .score 10), (32, .union 71 29), (78, .union 71 30),
  (19, .union 71 31), (18, .union 81 7), (10, .union 82 27), (1, .union 82 29), (17, .union 84 7),
  (73, .union 88 27), (9, .union 89 30), (12, .union 90 7), (6, .union 112 27), (48, .union 120 7),
  (31, .union 120 23), (8, .union 280 92), (201, .union 280 99), (197, .union 280 101), (200, .union 280 102),
  (147, .union 280 103), (9, .union 280 113), (12, .union 280 114), (3, .union 280 116), (3, .union 280 122),
  (131, .union 280 263), (5, .union 281 116), (67, .union 282 112), (95, .union 323 280), (14, .union 325 7),
  (93, .union 326 280), (32, .union 327 280), (2, .union 352 27), (7, .union 352 30), (8, .union 352 31),
  (44, .union 352 280), (153, .union 353 280), (9, .union 353 284), (105, .union 355 280), (161, .union 356 280),
  (100, .union 357 280), (103, .union 358 280), (188, .union 519 280), (23, .union 531 519), (85, .union 540 354),
  (3, .union 542 541), (122, .union 579 280), (118, .union 581 280), (120, .union 582 280), (176, .union 608 280),
  (37, .union 608 281), (189, .union 609 280), (192, .union 610 280), (137, .union 611 280), (188, .union 612 280),
  (133, .union 613 280), (136, .union 614 280), (142, .union 771 280), (148, .union 773 280), (25, .union 773 354),
  (144, .union 774 280), (103, .union 775 280), (54, .union 784 352), (130, .union 832 280), (83, .union 833 280),
  (86, .union 834 280), (82, .union 836 280), (90, .union 865 280), (94, .union 866 280), (11, .union 1031 27),
  (188, .union 1031 280), (14, .union 1043 263), (14, .union 1045 280), (17, .union 1046 7), (15, .union 1048 775),
  (7, .union 1048 1031), (7, .union 1049 30), (37, .union 1052 280), (47, .union 1052 868), (6, .union 1053 352),
  (116, .union 1091 280), (113, .union 1093 280), (115, .union 1094 280), (7, .union 1104 280), (183, .union 1120 280),
  (1, .union 1120 281), (26, .union 1120 284), (184, .union 1121 280), (187, .union 1122 280), (131, .union 1123 280),
  (183, .union 1124 280), (127, .union 1125 280), (130, .union 1126 280), (149, .union 1283 280), (140, .union 1285 280),
  (151, .union 1286 280), (5, .union 1286 1043), (111, .union 1287 280), (111, .union 1344 7), (50, .union 1345 1296),
  (19, .union 1348 533), (2, .union 1348 536), (55, .union 1348 792), (83, .union 1376 536), (31, .union 1376 771),
  (26, .union 1376 868), (9, .union 1376 1286), (79, .union 1377 1049), (5, .union 1377 1286), (11, .union 1378 592),
  (21, .union 1378 1050), (27, .union 1378 1285), (31, .union 1380 774), (50, .union 1380 1304), (78, .union 1539 864),
  (111, .union 1539 1048), (10, .union 1539 1054), (93, .union 1541 538), (17, .union 1541 539), (68, .union 1541 1050),
  (16, .union 1541 1344), (46, .union 1542 354), (48, .union 1542 536), (10, .union 1542 541), (11, .union 1542 1051),
  (81, .union 1542 1346), (1, .union 1542 1380), (22, .union 1543 534), (45, .union 1543 537), (75, .union 1543 864),
  (2, .union 1543 868), (71, .union 1552 352), (3, .union 1553 536), (3, .union 1553 1345), (9, .union 1554 354),
  (5, .union 1556 540), (33, .union 1560 583), (44, .union 1560 1095), (147, .union 1600 280), (105, .union 1601 280),
  (107, .union 1602 280), (46, .union 1604 537), (4, .union 1604 771), (1, .union 1604 1048), (25, .union 1604 1345),
  (28, .union 1604 1378), (175, .union 1632 280), (117, .union 1633 280), (120, .union 1634 280), (115, .union 1636 280),
  (66, .union 1792 29), (9, .union 1792 82), (86, .union 1792 280), (6, .union 1792 281), (9, .union 1792 284),
  (13, .union 1792 542), (160, .union 1793 280), (162, .union 1794 280), (102, .union 1795 280), (159, .union 1796 280),
  (97, .union 1797 280), (100, .union 1798 280), (8, .union 1799 280), (17, .union 1816 583), (22, .union 1816 1283),
  (69, .union 1856 280), (73, .union 1888 280), (40, .union 1920 263), (65, .union 1920 280), (15, .union 1920 281),
  (19, .union 1920 284), (77, .union 1920 325), (14, .union 1920 868), (1, .union 1920 1556), (184, .union 1921 280),
  (187, .union 1922 280), (111, .union 1923 280), (183, .union 1924 280), (105, .union 1925 280), (109, .union 1926 280),
  (41, .union 1927 280), (73, .union 1984 280), (77, .union 2016 280), (1100, .known 2047), (836, .known 2046),
  (842, .known 2045), (833, .known 2043), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919),
  (61, .fixed 273 false), (63, .fixed 274 false), (60, .fixed 276 false), (137, .fixed 321 false), (139, .fixed 322 false),
  (136, .fixed 324 false), (82, .fixed 529 false), (84, .fixed 530 false), (81, .fixed 532 false), (158, .fixed 577 false),
  (160, .fixed 578 false), (157, .fixed 580 false), (78, .fixed 1041 false), (80, .fixed 1042 false), (77, .fixed 1044 false),
  (154, .fixed 1089 false), (156, .fixed 1090 false), (153, .fixed 1092 false), (210, .fixed 259 false), (207, .fixed 261 false),
  (209, .fixed 262 false), (231, .fixed 515 false), (228, .fixed 517 false), (230, .fixed 518 false), (227, .fixed 1027 false),
  (224, .fixed 1029 false), (226, .fixed 1030 false), (201, .fixed 769 false), (203, .fixed 770 false), (200, .fixed 772 false),
  (197, .fixed 1281 false), (199, .fixed 1282 false), (196, .fixed 1284 false), (218, .fixed 1537 false), (220, .fixed 1538 false),
  (217, .fixed 1540 false), (91, .fixed 19 false), (88, .fixed 21 false), (90, .fixed 22 false), (167, .fixed 67 false),
  (164, .fixed 69 false), (166, .fixed 70 false), (144, .fixed 25 false), (146, .fixed 26 false), (143, .fixed 28 false),
  (220, .fixed 97 false), (222, .fixed 98 false), (219, .fixed 100 false), (9786, .fixed 280 true)]

def sixTree20Node9 : ShapeUnsat 11 sixTree20Shape sixTree20Fix9 :=
  .leaf sixTree20Combo9 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix9
    sixTree20Combo9 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node9

end UnionClosedBoundary.FiniteMask
