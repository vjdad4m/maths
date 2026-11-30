import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo22 : ShapeLPCombo 11 := [
  (16, .score 0), (6, .score 1), (28, .score 3), (14, .score 5), (18, .score 7),
  (6, .score 8), (6, .score 9), (6, .score 10), (53, .union 56 11), (141, .union 137 14),
  (150, .union 137 35), (101, .union 137 44), (63, .union 137 46), (143, .union 137 49), (251, .union 137 50),
  (115, .union 137 60), (66, .union 137 62), (107, .union 137 131), (65, .union 161 137), (133, .union 162 137),
  (18, .union 163 137), (95, .union 176 137), (114, .union 178 137), (209, .union 259 137), (47, .union 266 49),
  (21, .union 266 138), (33, .union 266 178), (114, .union 268 137), (140, .union 270 137), (148, .union 289 137),
  (216, .union 290 137), (124, .union 291 137), (25, .union 296 137), (61, .union 300 137), (256, .union 304 137),
  (264, .union 306 137), (141, .union 307 137), (109, .union 385 137), (37, .union 386 268), (30, .union 396 137),
  (131, .union 416 137), (103, .union 418 137), (112, .union 432 137), (7, .union 433 387), (114, .union 434 137),
  (155, .union 515 137), (67, .union 522 386), (114, .union 524 137), (15, .union 524 385), (52, .union 525 387),
  (140, .union 526 137), (133, .union 545 137), (216, .union 546 137), (124, .union 547 137), (58, .union 552 137),
  (61, .union 556 137), (256, .union 560 137), (20, .union 561 131), (105, .union 561 137), (264, .union 562 137),
  (141, .union 563 137), (61, .union 568 386), (63, .union 572 137), (10, .union 641 14), (12, .union 641 296),
  (15, .union 641 417), (54, .union 642 15), (23, .union 642 305), (15, .union 642 392), (2, .union 642 561),
  (11, .union 643 14), (52, .union 643 137), (31, .union 643 524), (11, .union 648 386), (30, .union 652 137),
  (113, .union 672 137), (103, .union 674 137), (35, .union 688 387), (54, .union 688 515), (7, .union 689 137),
  (114, .union 690 137), (159, .union 769 137), (21, .union 769 296), (11, .union 770 138), (75, .union 770 140),
  (51, .union 770 265), (200, .union 771 137), (26, .union 778 769), (137, .union 780 137), (93, .union 782 137),
  (214, .union 800 137), (121, .union 801 137), (209, .union 802 137), (261, .union 816 137), (137, .union 817 137),
  (245, .union 818 137), (52, .union 896 137), (30, .union 897 13), (8, .union 897 268), (30, .union 897 269),
  (96, .union 898 137), (37, .union 899 137), (100, .union 928 137), (48, .union 930 137), (111, .union 944 137),
  (48, .union 946 137), (179, .union 1027 137), (51, .union 1033 770), (61, .union 1034 642), (17, .union 1036 386),
  (60, .union 1036 641), (140, .union 1038 137), (148, .union 1057 137), (216, .union 1058 137), (124, .union 1059 137),
  (10, .union 1064 137), (23, .union 1064 897), (61, .union 1068 137), (256, .union 1072 137), (45, .union 1073 137),
  (28, .union 1073 641), (264, .union 1074 137), (141, .union 1075 137), (61, .union 1080 137), (63, .union 1084 137),
  (109, .union 1153 137), (15, .union 1153 545), (29, .union 1154 137), (22, .union 1154 269), (61, .union 1154 312),
  (49, .union 1155 561), (45, .union 1155 1073), (16, .union 1160 898), (131, .union 1184 137), (15, .union 1185 137),
  (103, .union 1186 137), (1, .union 1200 395), (43, .union 1200 770), (30, .union 1200 1027), (7, .union 1201 137),
  (114, .union 1202 137), (70, .union 1281 137), (14, .union 1281 1037), (75, .union 1281 1200), (275, .union 1282 137),
  (64, .union 1283 13), (56, .union 1283 1034), (37, .union 1283 1037), (22, .union 1283 1064), (37, .union 1288 642),
  (67, .union 1288 898), (64, .union 1290 1154), (21, .union 1290 1283), (137, .union 1292 137), (93, .union 1294 137),
  (214, .union 1312 137), (121, .union 1313 137), (209, .union 1314 137), (261, .union 1328 137), (137, .union 1329 137),
  (245, .union 1330 137), (141, .union 1408 137), (2, .union 1408 1034), (41, .union 1408 1036), (44, .union 1409 770),
  (43, .union 1409 1036), (4, .union 1409 1200), (21, .union 1410 137), (2, .union 1410 140), (33, .union 1410 142),
  (18, .union 1410 266), (28, .union 1410 778), (58, .union 1410 1073), (19, .union 1410 1160), (37, .union 1411 137),
  (100, .union 1440 137), (111, .union 1456 137), (48, .union 1458 137), (45, .union 1537 137), (32, .union 1537 432),
  (18, .union 1537 672), (68, .union 1537 776), (31, .union 1537 778), (13, .union 1537 1288), (256, .union 1538 137),
  (20, .union 1538 392), (40, .union 1539 137), (51, .union 1539 521), (26, .union 1539 522), (49, .union 1539 776),
  (3, .union 1539 1064), (30, .union 1539 1164), (101, .union 1544 896), (17, .union 1544 1154), (38, .union 1546 896),
  (48, .union 1546 1281), (137, .union 1548 137), (93, .union 1550 137), (214, .union 1568 137), (121, .union 1569 137),
  (209, .union 1570 137), (74, .union 1571 137), (261, .union 1584 137), (137, .union 1585 137), (245, .union 1586 137),
  (166, .union 1664 137), (24, .union 1664 648), (10, .union 1665 432), (15, .union 1665 673), (66, .union 1665 688),
  (153, .union 1666 305), (26, .union 1666 522), (37, .union 1667 137), (100, .union 1696 137), (48, .union 1698 137),
  (111, .union 1712 137), (14, .union 1713 137), (227, .union 1792 137), (46, .union 1792 177), (47, .union 1793 56),
  (63, .union 1793 58), (78, .union 1793 176), (8, .union 1793 178), (281, .union 1794 137), (5, .union 1794 138),
  (60, .union 1795 42), (8, .union 1795 50), (97, .union 1795 137), (2, .union 1795 178), (76, .union 1800 137),
  (6, .union 1800 1408), (90, .union 1804 137), (207, .union 1824 137), (178, .union 1826 137), (241, .union 1840 137),
  (75, .union 1841 137), (153, .union 1920 51), (23, .union 1920 177), (34, .union 1921 137), (26, .union 1922 51),
  (105, .union 1922 137), (10, .union 1922 179), (45, .union 1952 137), (44, .union 1968 137), (33, .union 1971 137),
  (204, .union 1984 137), (31, .union 1985 137), (158, .union 1986 137), (1100, .known 2047), (674, .known 2046),
  (880, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983), (17275, .fixed 137 true)]

def fiveTree40Node22 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix22 :=
  .leaf fiveTree40Combo22 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix22
    fiveTree40Combo22 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node22

end UnionClosedBoundary.FiniteMask
