import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo20 : ShapeLPCombo 11 := [
  (5, .score 0), (5, .score 1), (28, .score 3), (16, .score 5), (15, .score 7),
  (18, .score 8), (6, .score 9), (6, .score 10), (34, .union 131 58), (128, .union 176 11),
  (22, .union 176 58), (18, .union 176 139), (17, .union 177 142), (4, .union 178 141), (14, .union 179 142),
  (92, .union 259 56), (61, .union 259 141), (19, .union 259 176), (27, .union 259 178), (73, .union 268 49),
  (33, .union 270 178), (6, .union 387 305), (165, .union 392 13), (165, .union 392 14), (150, .union 392 15),
  (217, .union 392 35), (55, .union 392 41), (55, .union 392 42), (92, .union 392 44), (56, .union 392 45),
  (56, .union 392 46), (180, .union 392 49), (254, .union 392 50), (265, .union 392 51), (56, .union 392 57),
  (103, .union 392 60), (58, .union 392 61), (58, .union 392 62), (190, .union 392 131), (11, .union 392 143),
  (121, .union 392 163), (133, .union 392 177), (116, .union 392 178), (137, .union 392 179), (33, .union 392 269),
  (100, .union 392 291), (162, .union 392 304), (111, .union 392 307), (3, .union 398 306), (60, .union 416 392),
  (15, .union 417 392), (15, .union 418 392), (62, .union 432 392), (7, .union 433 397), (271, .union 515 392),
  (44, .union 523 392), (143, .union 524 392), (141, .union 525 392), (141, .union 526 392), (104, .union 527 392),
  (208, .union 547 392), (48, .union 552 392), (47, .union 556 392), (246, .union 560 392), (255, .union 561 392),
  (255, .union 562 392), (243, .union 563 392), (47, .union 568 387), (47, .union 572 392), (106, .union 643 306),
  (14, .union 643 524), (55, .union 648 643), (9, .union 649 392), (9, .union 650 392), (56, .union 652 387),
  (144, .union 672 392), (123, .union 673 392), (123, .union 674 392), (82, .union 675 392), (136, .union 688 392),
  (2, .union 688 398), (7, .union 688 434), (140, .union 689 392), (140, .union 690 392), (88, .union 691 392),
  (12, .union 776 515), (118, .union 800 392), (91, .union 801 392), (91, .union 802 392), (42, .union 803 392),
  (100, .union 817 392), (100, .union 818 392), (41, .union 819 392), (108, .union 896 392), (192, .union 897 392),
  (192, .union 898 392), (6, .union 928 392), (283, .union 1027 392), (26, .union 1035 643), (150, .union 1036 392),
  (7, .union 1036 896), (141, .union 1037 392), (141, .union 1038 392), (104, .union 1039 392), (208, .union 1059 392),
  (48, .union 1064 392), (47, .union 1068 392), (246, .union 1072 392), (255, .union 1073 392), (255, .union 1074 392),
  (243, .union 1075 392), (47, .union 1080 771), (24, .union 1155 780), (136, .union 1155 816), (55, .union 1160 1155),
  (9, .union 1161 392), (9, .union 1162 392), (40, .union 1164 392), (5, .union 1164 771), (144, .union 1184 392),
  (123, .union 1185 392), (123, .union 1186 392), (82, .union 1187 392), (69, .union 1200 392), (12, .union 1200 771),
  (140, .union 1201 392), (140, .union 1202 392), (88, .union 1203 392), (25, .union 1283 688), (18, .union 1283 776),
  (10, .union 1283 896), (68, .union 1283 1035), (30, .union 1288 1283), (24, .union 1292 392), (118, .union 1312 392),
  (91, .union 1313 392), (91, .union 1314 392), (42, .union 1315 392), (67, .union 1328 392), (53, .union 1328 899),
  (100, .union 1329 392), (100, .union 1330 392), (108, .union 1408 392), (17, .union 1408 771), (100, .union 1409 392),
  (100, .union 1410 392), (32, .union 1411 392), (2, .union 1411 816), (19, .union 1411 1200), (70, .union 1420 1200),
  (6, .union 1440 392), (293, .union 1539 392), (103, .union 1544 771), (11, .union 1544 1164), (13, .union 1545 398),
  (3, .union 1545 1155), (16, .union 1546 643), (35, .union 1547 1283), (132, .union 1548 392), (93, .union 1549 392),
  (93, .union 1550 392), (203, .union 1568 392), (199, .union 1569 392), (199, .union 1570 392), (175, .union 1571 392),
  (246, .union 1584 392), (232, .union 1585 392), (232, .union 1586 392), (197, .union 1587 392), (72, .union 1664 305),
  (69, .union 1664 1545), (69, .union 1664 1546), (69, .union 1665 305), (139, .union 1665 392), (38, .union 1666 306),
  (112, .union 1666 392), (58, .union 1666 397), (172, .union 1667 392), (14, .union 1667 398), (114, .union 1696 392),
  (71, .union 1697 392), (71, .union 1698 392), (129, .union 1712 392), (185, .union 1792 392), (29, .union 1793 177),
  (146, .union 1793 392), (176, .union 1794 392), (96, .union 1795 140), (50, .union 1795 523), (82, .union 1824 392),
  (89, .union 1840 392), (34, .union 1920 142), (12, .union 1920 163), (28, .union 1920 392), (17, .union 1920 1328),
  (42, .union 1921 392), (2, .union 1922 140), (40, .union 1922 392), (100, .union 1984 392), (41, .union 1985 392),
  (41, .union 1986 392), (1100, .known 2047), (890, .known 2046), (890, .known 2045), (1000, .known 2043),
  (1000, .known 2031), (1000, .known 1983), (62, .fixed 137 false), (62, .fixed 138 false), (151, .fixed 161 false),
  (151, .fixed 162 false), (37, .fixed 265 false), (37, .fixed 266 false), (126, .fixed 289 false), (126, .fixed 290 false),
  (121, .fixed 521 false), (121, .fixed 522 false), (210, .fixed 545 false), (210, .fixed 546 false), (121, .fixed 1033 false),
  (121, .fixed 1034 false), (210, .fixed 1057 false), (210, .fixed 1058 false), (133, .fixed 385 false), (133, .fixed 386 false),
  (217, .fixed 641 false), (217, .fixed 642 false), (192, .fixed 769 false), (192, .fixed 770 false), (217, .fixed 1153 false),
  (217, .fixed 1154 false), (192, .fixed 1281 false), (192, .fixed 1282 false), (276, .fixed 1537 false), (276, .fixed 1538 false),
  (15692, .fixed 392 true)]

def fiveTree40Node20 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix20 :=
  .leaf fiveTree40Combo20 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix20
    fiveTree40Combo20 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node20

end UnionClosedBoundary.FiniteMask
