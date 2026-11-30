import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo14 : ShapeLPCombo 11 := [
  (11, .score 0), (6, .score 1), (6, .score 2), (29, .score 4), (14, .score 6),
  (22, .score 8), (6, .score 9), (6, .score 10), (44, .union 82 7), (15, .union 82 19),
  (62, .union 112 19), (34, .union 116 23), (5, .union 261 26), (35, .union 262 69), (5, .union 263 25),
  (71, .union 263 99), (179, .union 273 7), (25, .union 273 22), (70, .union 273 26), (85, .union 273 27),
  (70, .union 273 28), (85, .union 273 29), (137, .union 273 30), (30, .union 273 31), (182, .union 273 67),
  (145, .union 273 69), (222, .union 273 70), (169, .union 273 71), (19, .union 273 81), (59, .union 273 84),
  (99, .union 273 88), (10, .union 273 89), (62, .union 273 90), (62, .union 273 92), (222, .union 273 97),
  (262, .union 273 98), (50, .union 273 99), (262, .union 273 100), (112, .union 273 101), (272, .union 273 102),
  (195, .union 273 103), (25, .union 273 112), (62, .union 273 114), (113, .union 273 120), (1, .union 273 121),
  (64, .union 273 122), (64, .union 273 124), (118, .union 273 259), (118, .union 273 261), (13, .union 273 263),
  (64, .union 321 273), (105, .union 322 273), (18, .union 323 273), (105, .union 324 273), (18, .union 325 7),
  (57, .union 326 273), (58, .union 358 273), (219, .union 515 273), (20, .union 515 352), (219, .union 517 273),
  (280, .union 518 273), (62, .union 519 273), (54, .union 519 353), (76, .union 529 273), (12, .union 531 326),
  (20, .union 531 517), (15, .union 532 519), (156, .union 536 273), (1, .union 537 273), (50, .union 537 519),
  (135, .union 538 273), (28, .union 539 273), (135, .union 540 273), (28, .union 541 273), (92, .union 542 273),
  (181, .union 577 273), (221, .union 578 273), (167, .union 579 273), (221, .union 580 273), (161, .union 581 273),
  (219, .union 582 273), (131, .union 583 273), (58, .union 592 273), (60, .union 600 273), (257, .union 608 273),
  (4, .union 608 519), (30, .union 609 519), (270, .union 610 273), (185, .union 611 273), (270, .union 612 273),
  (5, .union 613 21), (185, .union 613 273), (257, .union 614 273), (179, .union 615 273), (62, .union 632 273),
  (78, .union 769 26), (43, .union 769 273), (46, .union 770 534), (27, .union 771 25), (110, .union 772 530),
  (73, .union 773 609), (8, .union 773 611), (9, .union 774 28), (115, .union 774 609), (16, .union 775 537),
  (6, .union 775 581), (56, .union 832 273), (37, .union 832 771), (16, .union 833 273), (62, .union 834 273),
  (68, .union 836 273), (119, .union 864 273), (72, .union 866 273), (72, .union 868 273), (35, .union 1027 21),
  (205, .union 1027 273), (4, .union 1029 26), (121, .union 1029 354), (263, .union 1030 273), (16, .union 1030 358),
  (78, .union 1031 273), (40, .union 1031 280), (45, .union 1031 352), (10, .union 1031 357), (16, .union 1031 775),
  (6, .union 1031 834), (76, .union 1041 273), (116, .union 1042 262), (12, .union 1044 262), (77, .union 1044 770),
  (22, .union 1045 273), (52, .union 1046 772), (156, .union 1048 273), (1, .union 1049 273), (46, .union 1049 1031),
  (135, .union 1050 273), (28, .union 1051 273), (135, .union 1052 273), (28, .union 1053 273), (92, .union 1054 273),
  (5, .union 1089 259), (140, .union 1089 273), (221, .union 1090 273), (6, .union 1091 21), (161, .union 1091 273),
  (221, .union 1092 273), (161, .union 1093 273), (6, .union 1093 771), (219, .union 1094 273), (131, .union 1095 273),
  (58, .union 1104 273), (60, .union 1112 273), (188, .union 1120 273), (30, .union 1121 21), (188, .union 1121 273),
  (270, .union 1122 273), (185, .union 1123 273), (8, .union 1123 774), (270, .union 1124 273), (2, .union 1125 21),
  (191, .union 1125 273), (257, .union 1126 273), (145, .union 1127 273), (11, .union 1136 1029), (62, .union 1144 273),
  (78, .union 1281 28), (43, .union 1281 273), (35, .union 1282 1089), (15, .union 1283 273), (3, .union 1283 613),
  (73, .union 1283 1120), (106, .union 1284 273), (91, .union 1285 273), (85, .union 1286 25), (27, .union 1286 1044),
  (1, .union 1287 326), (36, .union 1287 1049), (1, .union 1287 1125), (104, .union 1344 273), (9, .union 1345 273),
  (68, .union 1346 273), (68, .union 1348 273), (10, .union 1350 273), (1, .union 1376 773), (73, .union 1376 1029),
  (8, .union 1377 773), (72, .union 1378 273), (66, .union 1380 273), (19, .union 1382 273), (15, .union 1537 353),
  (6, .union 1537 530), (38, .union 1537 534), (60, .union 1537 624), (8, .union 1537 865), (30, .union 1537 1043),
  (32, .union 1537 1046), (49, .union 1537 1136), (278, .union 1538 273), (66, .union 1539 273), (121, .union 1539 356),
  (32, .union 1539 533), (4, .union 1539 1045), (4, .union 1539 1286), (7, .union 1539 1345), (6, .union 1539 1380),
  (236, .union 1540 273), (10, .union 1540 355), (21, .union 1540 771), (11, .union 1540 832), (108, .union 1541 273),
  (79, .union 1541 352), (2, .union 1541 1043), (6, .union 1541 1045), (45, .union 1541 1376), (292, .union 1542 273),
  (197, .union 1543 273), (17, .union 1543 537), (39, .union 1552 770), (46, .union 1552 1282), (1, .union 1552 1539),
  (30, .union 1553 1029), (11, .union 1554 774), (72, .union 1554 1282), (56, .union 1556 1284), (27, .union 1556 1286),
  (18, .union 1558 519), (10, .union 1558 1282), (134, .union 1560 273), (26, .union 1561 273), (90, .union 1562 273),
  (90, .union 1564 273), (23, .union 1566 273), (220, .union 1600 273), (165, .union 1601 273), (218, .union 1602 273),
  (129, .union 1603 273), (218, .union 1604 273), (129, .union 1605 273), (192, .union 1606 273), (269, .union 1632 273),
  (191, .union 1633 273), (255, .union 1634 273), (143, .union 1635 273), (255, .union 1636 273), (143, .union 1637 273),
  (218, .union 1638 273), (132, .union 1792 273), (29, .union 1792 1552), (89, .union 1793 273), (23, .union 1794 99),
  (108, .union 1794 101), (10, .union 1794 113), (1, .union 1794 530), (36, .union 1795 99), (40, .union 1796 99),
  (102, .union 1796 532), (3, .union 1797 69), (12, .union 1797 112), (21, .union 1797 116), (92, .union 1798 22),
  (7, .union 1798 116), (66, .union 1856 273), (8, .union 1858 273), (18, .union 1860 273), (70, .union 1888 273),
  (176, .union 1920 273), (10, .union 1920 519), (6, .union 1920 1543), (4, .union 1921 263), (94, .union 1921 273),
  (162, .union 1922 273), (33, .union 1923 273), (162, .union 1924 273), (33, .union 1925 273), (108, .union 1926 273),
  (70, .union 1984 273), (74, .union 2016 273), (1100, .known 2047), (759, .known 2046), (881, .known 2045),
  (881, .known 2043), (1000, .known 2039), (1000, .known 2015), (1000, .known 1919), (19725, .fixed 273 true)]

def sixTree20Node14 : ShapeUnsat 11 sixTree20Shape sixTree20Fix14 :=
  .leaf sixTree20Combo14 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix14
    sixTree20Combo14 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node14

end UnionClosedBoundary.FiniteMask
