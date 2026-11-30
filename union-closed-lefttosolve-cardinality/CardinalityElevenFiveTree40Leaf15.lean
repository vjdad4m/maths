import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo15 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (19, .score 3), (19, .score 5), (17, .score 7),
  (10, .score 8), (9, .score 9), (9, .score 10), (4, .union 35 15), (28, .union 139 62),
  (41, .union 141 56), (79, .union 142 57), (23, .union 142 60), (23, .union 143 61), (28, .union 163 60),
  (85, .union 177 44), (17, .union 177 56), (23, .union 179 61), (33, .union 267 56), (5, .union 267 60),
  (24, .union 267 141), (26, .union 267 178), (17, .union 269 35), (30, .union 269 46), (39, .union 269 56),
  (76, .union 269 178), (162, .union 270 51), (58, .union 271 42), (37, .union 271 141), (79, .union 291 58),
  (9, .union 291 60), (108, .union 387 305), (2, .union 432 398), (2, .union 434 305), (34, .union 523 305),
  (2, .union 523 397), (34, .union 525 307), (53, .union 526 307), (11, .union 526 417), (17, .union 547 305),
  (30, .union 561 525), (11, .union 562 394), (29, .union 562 432), (94, .union 562 527), (11, .union 563 418),
  (18, .union 563 523), (117, .union 643 306), (7, .union 649 562), (3, .union 652 387), (54, .union 652 432),
  (27, .union 652 562), (10, .union 653 307), (10, .union 654 561), (46, .union 688 547), (10, .union 689 527),
  (10, .union 690 649), (82, .union 818 780), (2, .union 896 172), (68, .union 896 556), (68, .union 896 568),
  (72, .union 896 572), (77, .union 896 777), (77, .union 896 778), (83, .union 896 781), (83, .union 896 782),
  (77, .union 896 801), (77, .union 896 802), (83, .union 896 817), (45, .union 897 780), (45, .union 897 816),
  (2, .union 897 818), (100, .union 898 816), (100, .union 1035 896), (174, .union 1037 896), (174, .union 1038 896),
  (111, .union 1039 896), (100, .union 1059 896), (74, .union 1068 896), (174, .union 1073 896), (174, .union 1074 896),
  (111, .union 1075 896), (74, .union 1080 896), (32, .union 1155 547), (60, .union 1161 896), (23, .union 1162 896),
  (17, .union 1165 896), (17, .union 1166 896), (23, .union 1185 896), (23, .union 1186 896), (96, .union 1200 896),
  (17, .union 1201 896), (17, .union 1202 896), (17, .union 1283 673), (17, .union 1283 674), (71, .union 1283 896),
  (77, .union 1283 1164), (83, .union 1289 896), (83, .union 1290 896), (97, .union 1292 771), (59, .union 1292 1155),
  (90, .union 1294 896), (83, .union 1313 896), (83, .union 1314 896), (51, .union 1408 563), (95, .union 1408 896),
  (4, .union 1408 1328), (105, .union 1409 1328), (51, .union 1410 896), (8, .union 1410 1164), (46, .union 1410 1328),
  (28, .union 1411 896), (5, .union 1416 896), (5, .union 1440 896), (85, .union 1539 396), (2, .union 1539 433),
  (45, .union 1539 688), (57, .union 1539 1330), (89, .union 1545 896), (89, .union 1546 896), (8, .union 1547 896),
  (58, .union 1548 561), (17, .union 1548 650), (66, .union 1548 896), (21, .union 1548 899), (1, .union 1548 1329),
  (98, .union 1549 896), (45, .union 1550 306), (45, .union 1550 561), (8, .union 1550 896), (89, .union 1569 896),
  (89, .union 1570 896), (77, .union 1584 771), (22, .union 1584 780), (32, .union 1584 1155), (7, .union 1584 1293),
  (25, .union 1584 1330), (98, .union 1585 896), (98, .union 1586 896), (11, .union 1664 393), (40, .union 1664 523),
  (104, .union 1664 525), (104, .union 1665 526), (7, .union 1665 652), (58, .union 1666 1293), (54, .union 1666 1329),
  (35, .union 1667 1329), (12, .union 1672 896), (3, .union 1676 51), (12, .union 1696 896), (3, .union 1712 771),
  (129, .union 1792 35), (73, .union 1792 41), (83, .union 1793 11), (39, .union 1793 61), (25, .union 1793 561),
  (25, .union 1793 1293), (79, .union 1794 45), (49, .union 1794 46), (41, .union 1794 60), (2, .union 1794 780),
  (62, .union 1795 15), (47, .union 1795 60), (72, .union 1800 896), (6, .union 1804 816), (71, .union 1804 896),
  (72, .union 1824 896), (25, .union 1840 563), (40, .union 1840 896), (11, .union 1840 1164), (67, .union 1920 11),
  (45, .union 1920 44), (14, .union 1920 51), (1, .union 1920 271), (62, .union 1920 300), (14, .union 1921 42),
  (8, .union 1922 15), (57, .union 1922 62), (104, .union 1984 15), (8, .union 1985 1330), (8, .union 1986 897),
  (1100, .known 2047), (828, .known 2046), (828, .known 2045), (1000, .known 2043), (1000, .known 2031),
  (1000, .known 1983), (90, .fixed 137 false), (90, .fixed 138 false), (90, .fixed 161 false), (90, .fixed 162 false),
  (137, .fixed 265 false), (137, .fixed 266 false), (137, .fixed 289 false), (137, .fixed 290 false), (142, .fixed 521 false),
  (142, .fixed 522 false), (142, .fixed 545 false), (142, .fixed 546 false), (146, .fixed 1033 false), (146, .fixed 1034 false),
  (146, .fixed 1057 false), (146, .fixed 1058 false), (155, .fixed 385 false), (155, .fixed 386 false), (160, .fixed 641 false),
  (160, .fixed 642 false), (206, .fixed 769 false), (206, .fixed 770 false), (164, .fixed 1153 false), (164, .fixed 1154 false),
  (210, .fixed 1281 false), (210, .fixed 1282 false), (215, .fixed 1537 false), (215, .fixed 1538 false), (77, .fixed 392 false),
  (77, .fixed 416 false), (82, .fixed 648 false), (82, .fixed 672 false), (128, .fixed 776 false), (128, .fixed 800 false),
  (86, .fixed 1160 false), (86, .fixed 1184 false), (133, .fixed 1288 false), (133, .fixed 1312 false), (138, .fixed 1544 false),
  (138, .fixed 1568 false), (148, .fixed 140 false), (148, .fixed 176 false), (194, .fixed 268 false), (194, .fixed 304 false),
  (199, .fixed 524 false), (199, .fixed 560 false), (203, .fixed 1036 false), (203, .fixed 1072 false), (208, .fixed 13 false),
  (208, .fixed 14 false), (208, .fixed 49 false), (208, .fixed 50 false), (168, .fixed 131 false), (215, .fixed 259 false),
  (220, .fixed 515 false), (224, .fixed 1027 false), (13, .fixed 168 false), (59, .fixed 296 false), (64, .fixed 552 false),
  (68, .fixed 1064 false), (3863, .fixed 896 true)]

def fiveTree40Node15 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix15 :=
  .leaf fiveTree40Combo15 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix15
    fiveTree40Combo15 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node15

end UnionClosedBoundary.FiniteMask
