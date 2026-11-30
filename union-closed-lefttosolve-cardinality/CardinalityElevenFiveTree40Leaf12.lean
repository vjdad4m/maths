import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo12 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (21, .score 3), (26, .score 5), (9, .score 7),
  (11, .score 8), (9, .score 9), (8, .score 10), (70, .union 51 44), (57, .union 56 15),
  (15, .union 56 51), (7, .union 60 15), (77, .union 139 44), (106, .union 141 44), (28, .union 141 51),
  (21, .union 141 60), (106, .union 142 44), (49, .union 142 60), (83, .union 143 44), (36, .union 163 44),
  (113, .union 177 44), (28, .union 178 15), (85, .union 178 44), (32, .union 179 44), (55, .union 267 44),
  (133, .union 269 44), (133, .union 270 44), (56, .union 271 44), (14, .union 291 44), (5, .union 433 418),
  (5, .union 525 434), (12, .union 526 398), (42, .union 527 387), (35, .union 547 305), (46, .union 561 525),
  (10, .union 561 527), (8, .union 562 418), (55, .union 649 394), (43, .union 650 396), (22, .union 650 527),
  (7, .union 650 561), (19, .union 652 305), (91, .union 652 432), (42, .union 653 306), (55, .union 654 387),
  (36, .union 674 652), (49, .union 688 306), (6, .union 688 643), (32, .union 689 653), (28, .union 690 526),
  (4, .union 690 653), (102, .union 780 643), (14, .union 801 643), (28, .union 1035 908), (105, .union 1037 562),
  (15, .union 1037 899), (100, .union 1038 771), (5, .union 1038 817), (58, .union 1038 898), (29, .union 1059 908),
  (16, .union 1059 1039), (9, .union 1068 15), (68, .union 1074 771), (55, .union 1155 777), (14, .union 1155 928),
  (36, .union 1161 782), (12, .union 1161 898), (77, .union 1162 898), (9, .union 1162 1037), (30, .union 1164 688),
  (60, .union 1164 897), (71, .union 1165 387), (24, .union 1165 688), (28, .union 1166 561), (36, .union 1166 673),
  (5, .union 1166 780), (32, .union 1186 563), (76, .union 1200 897), (44, .union 1201 1155), (55, .union 1283 778),
  (21, .union 1283 1073), (64, .union 1289 899), (22, .union 1290 781), (69, .union 1292 643), (21, .union 1292 899),
  (12, .union 1292 1155), (41, .union 1292 1283), (45, .union 1294 1185), (23, .union 1314 561), (33, .union 1328 1164),
  (17, .union 1409 782), (59, .union 1409 1035), (101, .union 1409 1073), (55, .union 1410 904), (79, .union 1410 1039),
  (44, .union 1410 1075), (23, .union 1411 1294), (35, .union 1416 1037), (29, .union 1416 1411), (68, .union 1420 44),
  (20, .union 1539 305), (5, .union 1539 307), (6, .union 1539 650), (26, .union 1539 780), (91, .union 1539 816),
  (9, .union 1539 1080), (42, .union 1539 1290), (33, .union 1545 897), (54, .union 1545 1074), (9, .union 1546 527),
  (9, .union 1546 652), (4, .union 1546 688), (20, .union 1546 898), (5, .union 1546 944), (23, .union 1546 1313),
  (17, .union 1546 1456), (45, .union 1548 398), (1, .union 1548 547), (5, .union 1548 653), (46, .union 1548 1200),
  (67, .union 1548 1328), (36, .union 1549 1283), (59, .union 1549 1411), (76, .union 1550 1155), (24, .union 1569 393),
  (15, .union 1569 396), (5, .union 1569 818), (28, .union 1570 654), (17, .union 1570 1329), (100, .union 1584 525),
  (22, .union 1584 649), (25, .union 1585 1283), (19, .union 1585 1550), (44, .union 1586 526), (56, .union 1665 397),
  (4, .union 1665 525), (72, .union 1665 526), (68, .union 1665 1293), (14, .union 1666 417), (77, .union 1666 523),
  (34, .union 1666 781), (14, .union 1666 802), (38, .union 1666 1161), (23, .union 1666 1440), (75, .union 1667 396),
  (3, .union 1667 782), (44, .union 1667 1202), (17, .union 1667 1330), (86, .union 1672 44), (95, .union 1676 44),
  (45, .union 1696 44), (31, .union 1712 393), (12, .union 1712 1186), (177, .union 1793 44), (177, .union 1794 44),
  (111, .union 1795 44), (64, .union 1800 44), (41, .union 1804 1164), (27, .union 1804 1166), (23, .union 1824 44),
  (17, .union 1840 305), (177, .union 1920 44), (111, .union 1921 44), (111, .union 1922 44), (54, .union 1984 15),
  (152, .union 1984 44), (122, .union 1985 44), (122, .union 1986 44), (1100, .known 2047), (819, .known 2046),
  (819, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983), (132, .fixed 137 false),
  (132, .fixed 138 false), (99, .fixed 161 false), (99, .fixed 162 false), (114, .fixed 265 false), (114, .fixed 266 false),
  (82, .fixed 289 false), (82, .fixed 290 false), (132, .fixed 521 false), (132, .fixed 522 false), (99, .fixed 545 false),
  (99, .fixed 546 false), (139, .fixed 1033 false), (139, .fixed 1034 false), (106, .fixed 1057 false), (106, .fixed 1058 false),
  (202, .fixed 385 false), (202, .fixed 386 false), (219, .fixed 641 false), (219, .fixed 642 false), (202, .fixed 769 false),
  (202, .fixed 770 false), (226, .fixed 1153 false), (226, .fixed 1154 false), (209, .fixed 1281 false), (209, .fixed 1282 false),
  (226, .fixed 1537 false), (226, .fixed 1538 false), (114, .fixed 392 false), (82, .fixed 416 false), (132, .fixed 648 false),
  (99, .fixed 672 false), (114, .fixed 776 false), (82, .fixed 800 false), (139, .fixed 1160 false), (106, .fixed 1184 false),
  (121, .fixed 1288 false), (89, .fixed 1312 false), (139, .fixed 1544 false), (106, .fixed 1568 false), (192, .fixed 140 false),
  (159, .fixed 176 false), (175, .fixed 268 false), (142, .fixed 304 false), (192, .fixed 524 false), (159, .fixed 560 false),
  (199, .fixed 1036 false), (166, .fixed 1072 false), (192, .fixed 13 false), (192, .fixed 14 false), (159, .fixed 49 false),
  (159, .fixed 50 false), (219, .fixed 131 false), (202, .fixed 259 false), (219, .fixed 515 false), (226, .fixed 1027 false),
  (11, .fixed 168 false), (11, .fixed 552 false), (18, .fixed 1064 false), (202, .fixed 896 false), (209, .fixed 1408 false),
  (226, .fixed 1664 false), (209, .fixed 1792 false), (132, .fixed 11 false), (99, .fixed 35 false), (11, .fixed 41 false),
  (11, .fixed 42 false), (2670, .fixed 44 true)]

def fiveTree40Node12 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix12 :=
  .leaf fiveTree40Combo12 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix12
    fiveTree40Combo12 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node12

end UnionClosedBoundary.FiniteMask
