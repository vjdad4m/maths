import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo16 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (23, .score 3), (23, .score 5), (13, .score 7),
  (9, .score 8), (9, .score 9), (9, .score 10), (39, .union 35 11), (34, .union 56 11),
  (3, .union 60 35), (1, .union 141 46), (172, .union 168 15), (102, .union 168 35), (27, .union 168 41),
  (27, .union 168 42), (73, .union 168 44), (21, .union 168 45), (19, .union 168 46), (170, .union 168 51),
  (39, .union 168 56), (21, .union 168 57), (21, .union 168 58), (59, .union 168 60), (14, .union 168 61),
  (14, .union 168 62), (53, .union 168 139), (111, .union 168 141), (112, .union 168 142), (53, .union 168 143),
  (50, .union 168 163), (2, .union 172 163), (111, .union 177 168), (111, .union 178 168), (52, .union 179 168),
  (91, .union 267 168), (150, .union 269 168), (150, .union 270 168), (100, .union 271 168), (71, .union 291 11),
  (19, .union 291 60), (3, .union 387 306), (31, .union 394 306), (11, .union 417 296), (18, .union 418 396),
  (26, .union 433 306), (65, .union 523 432), (31, .union 525 393), (27, .union 525 398), (43, .union 527 307),
  (90, .union 547 525), (26, .union 562 434), (109, .union 562 526), (41, .union 563 526), (57, .union 563 527),
  (31, .union 650 561), (79, .union 652 306), (11, .union 652 562), (27, .union 673 397), (3, .union 673 562),
  (20, .union 689 417), (2, .union 689 525), (26, .union 690 523), (7, .union 782 781), (9, .union 818 771),
  (34, .union 818 780), (61, .union 896 781), (1, .union 908 777), (9, .union 928 780), (36, .union 1035 778),
  (3, .union 1035 817), (90, .union 1037 898), (75, .union 1038 896), (55, .union 1039 387), (6, .union 1064 781),
  (4, .union 1064 1059), (59, .union 1073 771), (40, .union 1073 816), (10, .union 1073 904), (31, .union 1074 897),
  (100, .union 1074 899), (34, .union 1075 1035), (5, .union 1155 561), (34, .union 1155 778), (52, .union 1155 782),
  (45, .union 1155 1037), (46, .union 1155 1075), (31, .union 1162 1059), (1, .union 1166 816), (18, .union 1166 1035),
  (12, .union 1185 899), (18, .union 1185 1074), (30, .union 1186 561), (90, .union 1200 771), (26, .union 1201 780),
  (22, .union 1202 777), (90, .union 1283 688), (5, .union 1283 780), (9, .union 1283 1075), (31, .union 1283 1161),
  (80, .union 1283 1164), (70, .union 1289 898), (62, .union 1290 771), (7, .union 1290 1037), (88, .union 1292 643),
  (41, .union 1292 1073), (38, .union 1294 780), (69, .union 1313 643), (124, .union 1328 387), (4, .union 1328 689),
  (83, .union 1408 561), (6, .union 1408 782), (69, .union 1408 802), (24, .union 1408 1059), (71, .union 1409 1038),
  (30, .union 1409 1059), (11, .union 1409 1164), (69, .union 1410 801), (21, .union 1410 817), (9, .union 1410 1165),
  (10, .union 1416 643), (1, .union 1420 168), (9, .union 1440 817), (32, .union 1539 172), (56, .union 1539 307),
  (73, .union 1539 396), (33, .union 1539 817), (7, .union 1539 1037), (9, .union 1539 1075), (9, .union 1539 1166),
  (9, .union 1545 782), (61, .union 1545 1410), (46, .union 1546 896), (23, .union 1546 1330), (1, .union 1547 1165),
  (129, .union 1548 897), (25, .union 1549 432), (49, .union 1549 1330), (12, .union 1550 418), (31, .union 1550 649),
  (30, .union 1550 674), (69, .union 1569 1411), (25, .union 1570 818), (43, .union 1570 1411), (10, .union 1584 306),
  (74, .union 1584 1293), (4, .union 1585 1202), (18, .union 1586 780), (5, .union 1586 818), (45, .union 1586 1039),
  (5, .union 1586 1283), (59, .union 1664 305), (11, .union 1664 552), (27, .union 1664 653), (17, .union 1664 1165),
  (69, .union 1664 1314), (90, .union 1665 305), (27, .union 1665 654), (6, .union 1665 817), (36, .union 1665 1294),
  (87, .union 1666 816), (73, .union 1666 1329), (44, .union 1667 1584), (68, .union 1667 1585), (10, .union 1672 168),
  (1, .union 1676 168), (9, .union 1696 168), (212, .union 1792 168), (198, .union 1793 168), (198, .union 1794 168),
  (159, .union 1795 168), (49, .union 1800 168), (48, .union 1804 1409), (29, .union 1824 168), (14, .union 1824 643),
  (4, .union 1824 1038), (47, .union 1840 777), (139, .union 1920 168), (86, .union 1921 168), (86, .union 1922 168),
  (159, .union 1984 168), (93, .union 1985 168), (93, .union 1986 168), (1100, .known 2047), (861, .known 2046),
  (861, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983), (98, .fixed 137 false),
  (98, .fixed 138 false), (97, .fixed 161 false), (97, .fixed 162 false), (128, .fixed 265 false), (128, .fixed 266 false),
  (127, .fixed 289 false), (127, .fixed 290 false), (128, .fixed 521 false), (128, .fixed 522 false), (127, .fixed 545 false),
  (127, .fixed 546 false), (128, .fixed 1033 false), (128, .fixed 1034 false), (127, .fixed 1057 false), (127, .fixed 1058 false),
  (198, .fixed 385 false), (198, .fixed 386 false), (198, .fixed 641 false), (198, .fixed 642 false), (228, .fixed 769 false),
  (228, .fixed 770 false), (198, .fixed 1153 false), (198, .fixed 1154 false), (228, .fixed 1281 false), (228, .fixed 1282 false),
  (228, .fixed 1537 false), (228, .fixed 1538 false), (82, .fixed 392 false), (81, .fixed 416 false), (82, .fixed 648 false),
  (81, .fixed 672 false), (112, .fixed 776 false), (111, .fixed 800 false), (82, .fixed 1160 false), (81, .fixed 1184 false),
  (112, .fixed 1288 false), (111, .fixed 1312 false), (112, .fixed 1544 false), (111, .fixed 1568 false), (145, .fixed 140 false),
  (144, .fixed 176 false), (174, .fixed 268 false), (173, .fixed 304 false), (174, .fixed 524 false), (173, .fixed 560 false),
  (174, .fixed 1036 false), (173, .fixed 1072 false), (191, .fixed 13 false), (191, .fixed 14 false), (190, .fixed 49 false),
  (190, .fixed 50 false), (215, .fixed 131 false), (245, .fixed 259 false), (245, .fixed 515 false), (245, .fixed 1027 false),
  (3463, .fixed 168 true)]

def fiveTree40Node16 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix16 :=
  .leaf fiveTree40Combo16 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix16
    fiveTree40Combo16 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node16

end UnionClosedBoundary.FiniteMask
