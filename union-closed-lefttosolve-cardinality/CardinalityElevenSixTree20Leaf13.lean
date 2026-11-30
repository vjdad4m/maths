import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo13 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (5, .score 2), (16, .score 4), (16, .score 6),
  (18, .score 8), (7, .score 9), (7, .score 10), (33, .union 90 7), (7, .union 97 27),
  (51, .union 100 27), (58, .union 101 26), (27, .union 101 27), (76, .union 102 25), (76, .union 259 19),
  (54, .union 259 21), (100, .union 259 22), (38, .union 259 23), (104, .union 259 26), (181, .union 259 28),
  (15, .union 259 30), (76, .union 259 67), (119, .union 259 69), (69, .union 259 70), (70, .union 259 81),
  (70, .union 259 82), (138, .union 259 84), (28, .union 259 85), (28, .union 259 86), (175, .union 259 88),
  (75, .union 259 89), (42, .union 259 90), (164, .union 259 92), (23, .union 259 93), (23, .union 259 94),
  (99, .union 259 97), (49, .union 259 98), (85, .union 259 99), (200, .union 259 100), (175, .union 259 112),
  (75, .union 259 113), (42, .union 259 114), (164, .union 259 116), (23, .union 259 117), (23, .union 259 118),
  (193, .union 259 120), (81, .union 259 121), (79, .union 259 122), (189, .union 259 124), (33, .union 262 114),
  (18, .union 263 120), (12, .union 277 259), (12, .union 278 259), (77, .union 280 97), (86, .union 280 98),
  (24, .union 282 102), (49, .union 284 101), (35, .union 284 103), (4, .union 286 259), (50, .union 336 259),
  (3, .union 340 259), (50, .union 344 259), (69, .union 352 25), (50, .union 368 259), (49, .union 376 259),
  (46, .union 515 22), (53, .union 515 30), (62, .union 517 352), (6, .union 518 282), (59, .union 518 354),
  (65, .union 519 259), (19, .union 531 259), (107, .union 533 259), (107, .union 534 259), (228, .union 536 259),
  (242, .union 540 259), (6, .union 541 259), (10, .union 542 7), (66, .union 542 259), (19, .union 579 259),
  (107, .union 581 259), (107, .union 582 259), (123, .union 592 259), (98, .union 596 259), (144, .union 600 259),
  (108, .union 604 259), (87, .union 608 29), (18, .union 609 518), (45, .union 609 519), (88, .union 610 259),
  (12, .union 611 259), (83, .union 612 259), (85, .union 612 538), (120, .union 613 259), (90, .union 614 259),
  (144, .union 624 259), (108, .union 628 259), (165, .union 632 259), (119, .union 636 259), (70, .union 769 28),
  (38, .union 770 356), (40, .union 770 542), (30, .union 772 281), (12, .union 772 326), (38, .union 773 609),
  (3, .union 774 358), (111, .union 784 259), (81, .union 788 259), (34, .union 796 259), (55, .union 796 262),
  (111, .union 832 259), (81, .union 836 259), (128, .union 864 259), (56, .union 868 259), (46, .union 1027 21),
  (3, .union 1027 542), (18, .union 1029 71), (65, .union 1029 259), (63, .union 1029 284), (12, .union 1029 325),
  (48, .union 1029 608), (56, .union 1030 537), (12, .union 1030 539), (113, .union 1030 541), (26, .union 1030 608),
  (1, .union 1031 67), (27, .union 1031 69), (32, .union 1031 868), (19, .union 1043 259), (107, .union 1045 259),
  (107, .union 1046 259), (187, .union 1048 259), (37, .union 1048 261), (13, .union 1050 7), (53, .union 1050 773),
  (88, .union 1050 774), (12, .union 1051 259), (232, .union 1052 259), (9, .union 1052 262), (1, .union 1052 358),
  (53, .union 1053 259), (67, .union 1053 772), (50, .union 1054 7), (63, .union 1054 259), (19, .union 1091 259),
  (107, .union 1093 259), (107, .union 1094 259), (123, .union 1104 259), (98, .union 1108 259), (144, .union 1112 259),
  (108, .union 1116 259), (29, .union 1120 7), (74, .union 1120 259), (96, .union 1120 261), (36, .union 1120 262),
  (154, .union 1121 259), (78, .union 1122 772), (12, .union 1123 7), (242, .union 1124 259), (17, .union 1125 25),
  (72, .union 1125 259), (34, .union 1126 259), (22, .union 1126 1027), (144, .union 1136 259), (108, .union 1140 259),
  (165, .union 1144 259), (119, .union 1148 259), (20, .union 1281 25), (4, .union 1281 357), (65, .union 1281 608),
  (30, .union 1281 612), (20, .union 1282 26), (69, .union 1282 538), (30, .union 1282 614), (1, .union 1283 19),
  (2, .union 1283 122), (46, .union 1284 21), (77, .union 1284 70), (64, .union 1284 1126), (91, .union 1285 537),
  (91, .union 1286 30), (111, .union 1296 259), (81, .union 1300 259), (29, .union 1304 259), (111, .union 1344 259),
  (81, .union 1348 259), (124, .union 1376 518), (4, .union 1376 769), (40, .union 1380 515), (45, .union 1380 769),
  (2, .union 1380 771), (59, .union 1537 353), (28, .union 1537 610), (6, .union 1537 1054), (99, .union 1537 1304),
  (108, .union 1538 259), (31, .union 1538 352), (53, .union 1538 609), (26, .union 1539 327), (8, .union 1539 536),
  (10, .union 1539 608), (12, .union 1539 1048), (100, .union 1540 355), (7, .union 1540 537), (154, .union 1540 1049),
  (109, .union 1541 356), (76, .union 1541 1122), (48, .union 1542 279), (128, .union 1542 792), (2, .union 1542 1380),
  (6, .union 1543 279), (44, .union 1543 612), (148, .union 1552 259), (37, .union 1552 1539), (88, .union 1553 259),
  (88, .union 1554 259), (176, .union 1556 259), (39, .union 1557 259), (39, .union 1558 259), (223, .union 1560 259),
  (93, .union 1561 259), (4, .union 1561 1539), (29, .union 1562 770), (67, .union 1562 1027), (204, .union 1564 259),
  (198, .union 1565 259), (37, .union 1566 259), (185, .union 1600 259), (76, .union 1601 259), (4, .union 1601 263),
  (8, .union 1601 1542), (57, .union 1602 1031), (176, .union 1604 259), (39, .union 1605 259), (39, .union 1606 259),
  (78, .union 1616 259), (85, .union 1624 259), (206, .union 1632 259), (6, .union 1632 519), (11, .union 1632 770),
  (96, .union 1633 259), (32, .union 1634 259), (64, .union 1634 517), (204, .union 1636 259), (85, .union 1637 259),
  (63, .union 1638 259), (85, .union 1648 259), (91, .union 1656 259), (35, .union 1792 31), (29, .union 1792 281),
  (30, .union 1792 282), (4, .union 1792 285), (14, .union 1792 610), (30, .union 1792 1125), (31, .union 1792 1602),
  (72, .union 1793 1308), (48, .union 1794 98), (24, .union 1794 610), (20, .union 1795 71), (160, .union 1796 259),
  (19, .union 1797 259), (2, .union 1798 259), (17, .union 1798 1308), (62, .union 1808 517), (65, .union 1816 259),
  (62, .union 1856 259), (46, .union 1888 259), (19, .union 1888 517), (5, .union 1920 7), (86, .union 1920 29),
  (15, .union 1920 30), (74, .union 1920 102), (28, .union 1920 355), (77, .union 1921 259), (39, .union 1922 101),
  (38, .union 1922 259), (185, .union 1924 259), (14, .union 1925 259), (14, .union 1926 259), (65, .union 1936 259),
  (68, .union 1944 259), (65, .union 1984 259), (68, .union 2016 259), (1100, .known 2047), (684, .known 2046),
  (684, .known 2045), (891, .known 2043), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919),
  (57, .fixed 273 false), (57, .fixed 274 false), (126, .fixed 276 false), (57, .fixed 321 false), (57, .fixed 322 false),
  (126, .fixed 324 false), (131, .fixed 529 false), (131, .fixed 530 false), (200, .fixed 532 false), (131, .fixed 577 false),
  (131, .fixed 578 false), (200, .fixed 580 false), (131, .fixed 1041 false), (131, .fixed 1042 false), (200, .fixed 1044 false),
  (131, .fixed 1089 false), (131, .fixed 1090 false), (200, .fixed 1092 false), (13392, .fixed 259 true)]

def sixTree20Node13 : ShapeUnsat 11 sixTree20Shape sixTree20Fix13 :=
  .leaf sixTree20Combo13 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix13
    sixTree20Combo13 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node13

end UnionClosedBoundary.FiniteMask
