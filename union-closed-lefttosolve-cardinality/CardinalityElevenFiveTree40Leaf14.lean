import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo14 : ShapeLPCombo 11 := [
  (94, .score 0), (95, .score 1), (266, .score 3), (196, .score 5), (84, .score 7),
  (94, .score 8), (88, .score 9), (84, .score 10), (851, .union 35 11), (392, .union 51 11),
  (758, .union 56 11), (846, .union 60 11), (154, .union 139 35), (1004, .union 141 51), (77, .union 143 51),
  (788, .union 163 11), (91, .union 172 11), (528, .union 177 11), (111, .union 177 41), (1000, .union 177 142),
  (1161, .union 178 11), (853, .union 179 11), (63, .union 267 178), (337, .union 269 44), (70, .union 269 51),
  (307, .union 270 35), (410, .union 270 178), (698, .union 291 11), (161, .union 396 306), (182, .union 417 387),
  (121, .union 432 307), (158, .union 432 393), (82, .union 434 397), (185, .union 434 433), (31, .union 523 306),
  (31, .union 527 305), (154, .union 561 394), (224, .union 562 305), (935, .union 562 525), (53, .union 562 556),
  (136, .union 563 305), (53, .union 568 561), (611, .union 643 417), (689, .union 643 418), (673, .union 652 433),
  (385, .union 652 562), (147, .union 653 306), (142, .union 654 306), (30, .union 674 387), (99, .union 674 418),
  (116, .union 674 643), (229, .union 688 306), (621, .union 688 307), (843, .union 688 396), (222, .union 689 305),
  (77, .union 689 398), (318, .union 689 434), (229, .union 690 561), (967, .union 780 561), (228, .union 802 771),
  (116, .union 816 778), (812, .union 898 817), (128, .union 908 689), (120, .union 928 771), (111, .union 928 897),
  (17, .union 928 898), (36, .union 944 781), (68, .union 1035 816), (1004, .union 1037 816), (788, .union 1059 898),
  (91, .union 1068 11), (512, .union 1073 944), (97, .union 1074 816), (1151, .union 1074 897), (212, .union 1075 904),
  (86, .union 1075 1035), (634, .union 1155 547), (94, .union 1155 673), (196, .union 1155 690), (56, .union 1161 1075),
  (199, .union 1164 561), (631, .union 1164 1073), (193, .union 1165 1075), (498, .union 1185 897), (71, .union 1185 1155),
  (858, .union 1186 387), (338, .union 1200 643), (133, .union 1200 1164), (245, .union 1201 1162), (188, .union 1201 1166),
  (101, .union 1202 899), (174, .union 1202 1073), (277, .union 1283 801), (21, .union 1283 1186), (1049, .union 1283 1200),
  (158, .union 1289 1074), (154, .union 1290 1073), (35, .union 1292 1200), (77, .union 1294 944), (159, .union 1313 771),
  (182, .union 1313 1283), (646, .union 1314 771), (178, .union 1328 689), (419, .union 1328 771), (20, .union 1328 908),
  (77, .union 1328 1039), (306, .union 1328 1075), (640, .union 1328 1155), (807, .union 1409 818), (88, .union 1409 928),
  (168, .union 1409 1073), (65, .union 1409 1313), (72, .union 1409 1314), (478, .union 1410 801), (407, .union 1410 802),
  (509, .union 1410 928), (132, .union 1410 1164), (22, .union 1410 1185), (174, .union 1410 1200), (71, .union 1410 1314),
  (752, .union 1411 673), (294, .union 1411 1185), (134, .union 1416 1201), (193, .union 1420 11), (130, .union 1440 1155),
  (969, .union 1456 1292), (116, .union 1539 547), (949, .union 1539 1038), (193, .union 1539 1161), (276, .union 1539 1313),
  (221, .union 1539 1440), (212, .union 1545 1201), (207, .union 1546 305), (1058, .union 1548 432), (147, .union 1549 1329),
  (142, .union 1550 305), (138, .union 1569 898), (111, .union 1569 1313), (598, .union 1569 1409), (633, .union 1570 387),
  (93, .union 1570 771), (116, .union 1570 802), (91, .union 1584 432), (267, .union 1584 434), (31, .union 1584 782),
  (899, .union 1584 899), (91, .union 1584 1080), (91, .union 1584 1201), (222, .union 1584 1329), (493, .union 1585 690),
  (229, .union 1585 1074), (28, .union 1585 1155), (173, .union 1585 1283), (32, .union 1586 525), (298, .union 1586 944),
  (100, .union 1586 1201), (488, .union 1586 1329), (586, .union 1665 305), (85, .union 1665 523), (207, .union 1665 650),
  (316, .union 1665 816), (444, .union 1665 1202), (82, .union 1665 1293), (130, .union 1665 1440), (962, .union 1666 526),
  (212, .union 1666 649), (5, .union 1666 674), (51, .union 1666 1038), (97, .union 1666 1202), (115, .union 1666 1416),
  (403, .union 1666 1440), (591, .union 1667 674), (520, .union 1667 1330), (302, .union 1672 11), (259, .union 1676 11),
  (937, .union 1696 11), (702, .union 1712 306), (332, .union 1712 1330), (909, .union 1793 15), (433, .union 1793 44),
  (227, .union 1793 269), (191, .union 1793 270), (1475, .union 1794 11), (280, .union 1794 269), (892, .union 1795 11),
  (108, .union 1795 42), (212, .union 1800 432), (147, .union 1804 1202), (846, .union 1824 11), (132, .union 1840 306),
  (671, .union 1840 563), (121, .union 1840 777), (1851, .union 1920 11), (1116, .union 1921 11), (1100, .union 1922 11),
  (11, .union 1922 56), (2151, .union 1984 11), (1229, .union 1985 11), (1222, .union 1986 11), (11000, .known 2047),
  (8026, .known 2046), (8015, .known 2045), (10000, .known 2043), (10000, .known 2031), (10000, .known 1983),
  (892, .fixed 137 false), (889, .fixed 138 false), (1386, .fixed 161 false), (1382, .fixed 162 false), (822, .fixed 265 false),
  (818, .fixed 266 false), (1315, .fixed 289 false), (1312, .fixed 290 false), (863, .fixed 521 false), (860, .fixed 522 false),
  (1357, .fixed 545 false), (1353, .fixed 546 false), (892, .fixed 1033 false), (889, .fixed 1034 false), (1386, .fixed 1057 false),
  (1382, .fixed 1058 false), (2096, .fixed 385 false), (2093, .fixed 386 false), (2138, .fixed 641 false), (2134, .fixed 642 false),
  (2067, .fixed 769 false), (2064, .fixed 770 false), (2167, .fixed 1153 false), (2164, .fixed 1154 false), (2096, .fixed 1281 false),
  (2093, .fixed 1282 false), (2138, .fixed 1537 false), (2134, .fixed 1538 false), (892, .fixed 392 false), (1386, .fixed 416 false),
  (934, .fixed 648 false), (1427, .fixed 672 false), (863, .fixed 776 false), (1357, .fixed 800 false), (963, .fixed 1160 false),
  (1457, .fixed 1184 false), (892, .fixed 1288 false), (1386, .fixed 1312 false), (934, .fixed 1544 false), (1427, .fixed 1568 false),
  (1550, .fixed 140 false), (2044, .fixed 176 false), (1480, .fixed 268 false), (1973, .fixed 304 false), (1521, .fixed 524 false),
  (2015, .fixed 560 false), (1550, .fixed 1036 false), (2044, .fixed 1072 false), (1480, .fixed 13 false), (1476, .fixed 14 false),
  (1973, .fixed 49 false), (1970, .fixed 50 false), (2093, .fixed 131 false), (2022, .fixed 259 false), (2064, .fixed 515 false),
  (2093, .fixed 1027 false), (182, .fixed 168 false), (111, .fixed 296 false), (153, .fixed 552 false), (182, .fixed 1064 false),
  (2138, .fixed 896 false), (2167, .fixed 1408 false), (2209, .fixed 1664 false), (2138, .fixed 1792 false), (19812, .fixed 11 true)]

def fiveTree40Node14 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix14 :=
  .leaf fiveTree40Combo14 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix14
    fiveTree40Combo14 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node14

end UnionClosedBoundary.FiniteMask
