import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo13 : ShapeLPCombo 11 := [
  (10, .score 0), (8, .score 1), (20, .score 3), (26, .score 5), (9, .score 7),
  (9, .score 8), (9, .score 9), (9, .score 10), (101, .union 51 41), (73, .union 56 15),
  (10, .union 58 41), (68, .union 60 15), (76, .union 139 41), (124, .union 141 41), (8, .union 141 42),
  (12, .union 141 60), (1, .union 141 62), (166, .union 142 41), (2, .union 142 44), (82, .union 143 41),
  (22, .union 163 41), (124, .union 177 41), (114, .union 178 41), (15, .union 179 41), (76, .union 267 41),
  (124, .union 269 41), (11, .union 269 42), (10, .union 269 46), (153, .union 270 41), (15, .union 270 44),
  (82, .union 271 41), (22, .union 291 41), (37, .union 387 305), (69, .union 387 306), (22, .union 523 393),
  (31, .union 523 434), (42, .union 525 393), (47, .union 525 398), (104, .union 526 432), (6, .union 527 394),
  (19, .union 527 397), (22, .union 547 525), (16, .union 643 523), (47, .union 649 394), (5, .union 649 526),
  (74, .union 650 387), (3, .union 652 433), (22, .union 652 527), (50, .union 653 398), (50, .union 654 397),
  (34, .union 674 525), (45, .union 688 306), (59, .union 688 652), (114, .union 780 562), (28, .union 780 771),
  (42, .union 898 816), (39, .union 908 561), (9, .union 908 898), (18, .union 944 643), (71, .union 1037 899),
  (50, .union 1038 897), (69, .union 1039 781), (114, .union 1074 771), (31, .union 1155 690), (66, .union 1155 777),
  (28, .union 1155 1037), (19, .union 1155 1059), (66, .union 1161 782), (23, .union 1162 897), (100, .union 1164 898),
  (14, .union 1165 782), (42, .union 1165 897), (13, .union 1165 908), (8, .union 1166 782), (20, .union 1166 802),
  (40, .union 1166 899), (23, .union 1186 1164), (11, .union 1186 1185), (57, .union 1200 643), (53, .union 1283 778),
  (61, .union 1283 816), (35, .union 1283 1164), (66, .union 1289 1162), (89, .union 1290 643), (9, .union 1292 782),
  (11, .union 1292 1039), (19, .union 1292 1155), (29, .union 1294 818), (24, .union 1294 928), (17, .union 1294 1037),
  (3, .union 1294 1059), (17, .union 1314 898), (34, .union 1328 561), (38, .union 1328 771), (11, .union 1328 801),
  (18, .union 1328 1166), (109, .union 1409 1038), (42, .union 1409 1292), (21, .union 1410 778), (78, .union 1410 904),
  (9, .union 1410 1038), (47, .union 1410 1200), (11, .union 1410 1313), (2, .union 1416 1039), (77, .union 1416 1411),
  (85, .union 1420 41), (24, .union 1440 1294), (18, .union 1456 1409), (86, .union 1539 396), (13, .union 1539 649),
  (34, .union 1539 1292), (46, .union 1539 1293), (66, .union 1545 396), (24, .union 1546 898), (23, .union 1546 1293),
  (34, .union 1546 1411), (15, .union 1548 307), (11, .union 1548 417), (34, .union 1548 418), (28, .union 1548 527),
  (9, .union 1548 654), (11, .union 1548 673), (3, .union 1548 689), (11, .union 1548 1314), (3, .union 1548 1329),
  (31, .union 1548 1330), (1, .union 1548 1456), (1, .union 1549 393), (42, .union 1549 1292), (25, .union 1549 1410),
  (36, .union 1550 394), (7, .union 1550 396), (19, .union 1550 653), (18, .union 1550 1155), (11, .union 1569 1166),
  (3, .union 1570 817), (2, .union 1570 818), (30, .union 1570 1037), (54, .union 1584 305), (30, .union 1584 1283),
  (3, .union 1585 1328), (16, .union 1586 780), (15, .union 1586 802), (7, .union 1665 523), (59, .union 1665 526),
  (15, .union 1665 563), (42, .union 1665 652), (38, .union 1665 654), (7, .union 1665 1546), (7, .union 1666 527),
  (76, .union 1666 1035), (91, .union 1666 1073), (15, .union 1666 1075), (3, .union 1666 1201), (15, .union 1667 650),
  (32, .union 1667 652), (15, .union 1667 778), (31, .union 1667 1202), (19, .union 1667 1584), (78, .union 1672 41),
  (85, .union 1676 41), (24, .union 1696 41), (18, .union 1712 1550), (169, .union 1793 41), (192, .union 1794 41),
  (111, .union 1795 41), (78, .union 1800 41), (54, .union 1804 897), (24, .union 1804 908), (6, .union 1804 1314),
  (24, .union 1824 41), (18, .union 1840 561), (182, .union 1920 41), (99, .union 1921 41), (127, .union 1922 41),
  (211, .union 1984 41), (107, .union 1985 41), (141, .union 1986 41), (1100, .known 2047), (785, .known 2046),
  (838, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983), (124, .fixed 137 false),
  (142, .fixed 138 false), (82, .fixed 161 false), (100, .fixed 162 false), (124, .fixed 265 false), (142, .fixed 266 false),
  (82, .fixed 289 false), (100, .fixed 290 false), (124, .fixed 521 false), (142, .fixed 522 false), (82, .fixed 545 false),
  (100, .fixed 546 false), (124, .fixed 1033 false), (142, .fixed 1034 false), (82, .fixed 1057 false), (100, .fixed 1058 false),
  (205, .fixed 385 false), (222, .fixed 386 false), (205, .fixed 641 false), (222, .fixed 642 false), (205, .fixed 769 false),
  (222, .fixed 770 false), (205, .fixed 1153 false), (222, .fixed 1154 false), (205, .fixed 1281 false), (222, .fixed 1282 false),
  (205, .fixed 1537 false), (222, .fixed 1538 false), (134, .fixed 392 false), (92, .fixed 416 false), (134, .fixed 648 false),
  (92, .fixed 672 false), (134, .fixed 776 false), (92, .fixed 800 false), (134, .fixed 1160 false), (92, .fixed 1184 false),
  (134, .fixed 1288 false), (92, .fixed 1312 false), (134, .fixed 1544 false), (92, .fixed 1568 false), (196, .fixed 140 false),
  (154, .fixed 176 false), (196, .fixed 268 false), (154, .fixed 304 false), (196, .fixed 524 false), (154, .fixed 560 false),
  (196, .fixed 1036 false), (154, .fixed 1072 false), (186, .fixed 13 false), (204, .fixed 14 false), (144, .fixed 49 false),
  (162, .fixed 50 false), (213, .fixed 131 false), (213, .fixed 259 false), (213, .fixed 515 false), (213, .fixed 1027 false),
  (11, .fixed 168 false), (11, .fixed 296 false), (11, .fixed 552 false), (11, .fixed 1064 false), (215, .fixed 896 false),
  (215, .fixed 1408 false), (215, .fixed 1664 false), (215, .fixed 1792 false), (132, .fixed 11 false), (90, .fixed 35 false),
  (3002, .fixed 41 true)]

def fiveTree40Node13 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix13 :=
  .leaf fiveTree40Combo13 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix13
    fiveTree40Combo13 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node13

end UnionClosedBoundary.FiniteMask
