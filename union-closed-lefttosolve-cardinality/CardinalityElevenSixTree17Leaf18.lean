import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree17Combo18 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (28, .score 5),
  (10, .score 7), (9, .score 8), (9, .score 9), (9, .score 10), (5, .union 45 15),
  (5, .union 58 46), (50, .union 135 58), (83, .union 141 53), (29, .union 141 58), (98, .union 163 15),
  (78, .union 163 51), (83, .union 163 54), (79, .union 163 57), (88, .union 163 60), (118, .union 163 135),
  (118, .union 163 139), (61, .union 163 141), (98, .union 163 142), (5, .union 163 143), (74, .union 177 15),
  (74, .union 178 142), (13, .union 180 139), (66, .union 180 163), (70, .union 184 163), (181, .union 270 163),
  (83, .union 305 269), (83, .union 306 269), (37, .union 312 139), (51, .union 312 267), (273, .union 314 163),
  (5, .union 395 293), (5, .union 397 298), (7, .union 397 391), (178, .union 519 163), (178, .union 523 163),
  (183, .union 526 525), (294, .union 527 163), (19, .union 561 143), (39, .union 562 267), (45, .union 562 398),
  (86, .union 564 263), (3, .union 564 269), (2, .union 572 269), (5, .union 647 297), (1, .union 647 391),
  (24, .union 647 397), (25, .union 647 432), (11, .union 647 556), (4, .union 651 395), (106, .union 653 271),
  (4, .union 654 271), (5, .union 654 294), (10, .union 654 391), (4, .union 654 647), (2, .union 676 651),
  (2, .union 680 398), (80, .union 688 391), (111, .union 775 163), (111, .union 779 163), (117, .union 782 163),
  (3, .union 898 647), (2, .union 898 897), (102, .union 899 163), (66, .union 904 561), (106, .union 905 163),
  (2, .union 908 547), (56, .union 1031 179), (89, .union 1031 568), (6, .union 1035 549), (4, .union 1035 651),
  (86, .union 1035 816), (32, .union 1035 900), (48, .union 1035 906), (48, .union 1037 781), (125, .union 1037 897),
  (54, .union 1038 432), (70, .union 1038 901), (57, .union 1038 906), (6, .union 1039 550), (6, .union 1039 554),
  (5, .union 1061 398), (21, .union 1076 395), (76, .union 1080 898), (8, .union 1080 904), (5, .union 1159 1065),
  (9, .union 1159 1068), (83, .union 1159 1073), (7, .union 1163 267), (79, .union 1163 654), (11, .union 1163 804),
  (2, .union 1163 824), (17, .union 1165 263), (9, .union 1165 300), (65, .union 1165 651), (6, .union 1165 802),
  (7, .union 1165 1031), (27, .union 1166 263), (2, .union 1166 820), (74, .union 1166 898), (42, .union 1287 143),
  (27, .union 1291 647), (60, .union 1294 395), (6, .union 1294 553), (9, .union 1294 783), (5, .union 1294 1066),
  (1, .union 1294 1080), (5, .union 1313 897), (9, .union 1320 902), (12, .union 1328 897), (8, .union 1328 1037),
  (67, .union 1328 1291), (85, .union 1409 904), (5, .union 1409 1062), (83, .union 1409 1074), (172, .union 1410 163),
  (90, .union 1411 163), (8, .union 1411 184), (20, .union 1412 904), (35, .union 1412 1076), (25, .union 1413 651),
  (78, .union 1413 1200), (19, .union 1414 898), (35, .union 1414 901), (2, .union 1414 928), (32, .union 1414 1076),
  (7, .union 1414 1287), (9, .union 1414 1316), (30, .union 1416 897), (147, .union 1416 900), (104, .union 1417 163),
  (104, .union 1418 163), (109, .union 1420 163), (111, .union 1543 163), (111, .union 1547 163), (117, .union 1549 163),
  (117, .union 1550 163), (9, .union 1551 395), (6, .union 1569 1287), (11, .union 1576 263), (49, .union 1665 267),
  (88, .union 1665 308), (11, .union 1665 397), (6, .union 1665 801), (8, .union 1665 808), (11, .union 1665 1294),
  (31, .union 1666 267), (57, .union 1666 397), (15, .union 1666 1291), (2, .union 1666 1588), (35, .union 1667 263),
  (52, .union 1667 398), (6, .union 1667 1570), (2, .union 1667 1592), (110, .union 1668 908), (69, .union 1668 1666),
  (4, .union 1669 1031), (55, .union 1669 1287), (11, .union 1669 1572), (36, .union 1669 1584), (175, .union 1670 163),
  (4, .union 1672 57), (116, .union 1672 163), (5, .union 1672 1314), (53, .union 1672 1584), (106, .union 1673 163),
  (106, .union 1674 163), (111, .union 1676 163), (2, .union 1677 1080), (2, .union 1678 808), (1, .union 1696 1159),
  (68, .union 1793 781), (115, .union 1793 1293), (71, .union 1794 163), (4, .union 1794 654), (3, .union 1794 816),
  (96, .union 1794 902), (8, .union 1794 1039), (89, .union 1795 1039), (23, .union 1795 1294), (188, .union 1796 163),
  (117, .union 1797 163), (117, .union 1798 163), (9, .union 1799 143), (188, .union 1800 163), (117, .union 1801 163),
  (117, .union 1802 163), (9, .union 1803 143), (122, .union 1804 1412), (247, .union 1805 163), (15, .union 1806 143),
  (11, .union 1824 269), (2, .union 1840 163), (156, .union 1920 163), (18, .union 1920 1031), (4, .union 1920 1667),
  (106, .union 1921 163), (106, .union 1922 163), (111, .union 1924 163), (2, .union 1925 163), (117, .union 1926 163),
  (111, .union 1928 163), (117, .union 1929 163), (2, .union 1930 163), (407, .union 1932 163), (207, .union 1984 163),
  (116, .union 1985 163), (116, .union 1986 163), (122, .union 1988 163), (122, .union 1992 163), (3, .union 1996 1031),
  (1100, .known 2047), (806, .known 2046), (806, .known 2045), (817, .known 2043), (817, .known 2039),
  (1000, .known 2031), (1000, .known 1983), (203, .fixed 131 false), (206, .fixed 133 false), (206, .fixed 134 false),
  (206, .fixed 137 false), (206, .fixed 138 false), (210, .fixed 140 false), (210, .fixed 259 false), (213, .fixed 261 false),
  (213, .fixed 262 false), (213, .fixed 265 false), (213, .fixed 266 false), (217, .fixed 268 false), (211, .fixed 515 false),
  (215, .fixed 517 false), (215, .fixed 518 false), (215, .fixed 521 false), (215, .fixed 522 false), (218, .fixed 524 false),
  (210, .fixed 1027 false), (213, .fixed 1029 false), (213, .fixed 1030 false), (213, .fixed 1033 false), (213, .fixed 1034 false),
  (217, .fixed 1036 false), (206, .fixed 385 false), (206, .fixed 386 false), (210, .fixed 388 false), (210, .fixed 392 false),
  (207, .fixed 641 false), (207, .fixed 642 false), (211, .fixed 644 false), (211, .fixed 648 false), (215, .fixed 769 false),
  (215, .fixed 770 false), (218, .fixed 772 false), (218, .fixed 776 false), (206, .fixed 1153 false), (206, .fixed 1154 false),
  (210, .fixed 1156 false), (210, .fixed 1160 false), (213, .fixed 1281 false), (213, .fixed 1282 false), (217, .fixed 1284 false),
  (217, .fixed 1288 false), (215, .fixed 1537 false), (215, .fixed 1538 false), (218, .fixed 1540 false), (218, .fixed 1544 false),
  (69, .fixed 161 false), (69, .fixed 162 false), (72, .fixed 164 false), (72, .fixed 168 false), (76, .fixed 289 false),
  (76, .fixed 290 false), (79, .fixed 292 false), (79, .fixed 296 false), (77, .fixed 545 false), (77, .fixed 546 false),
  (80, .fixed 548 false), (80, .fixed 552 false), (76, .fixed 1057 false), (76, .fixed 1058 false), (79, .fixed 1060 false),
  (79, .fixed 1064 false), (72, .fixed 35 false), (76, .fixed 37 false), (76, .fixed 38 false), (76, .fixed 41 false),
  (76, .fixed 42 false), (79, .fixed 44 false), (72, .fixed 416 false), (73, .fixed 672 false), (80, .fixed 800 false),
  (72, .fixed 1184 false), (79, .fixed 1312 false), (80, .fixed 1568 false), (210, .fixed 7 false), (210, .fixed 11 false),
  (213, .fixed 13 false), (213, .fixed 14 false), (137, .fixed 49 false), (137, .fixed 50 false), (140, .fixed 52 false),
  (140, .fixed 56 false), (211, .fixed 896 false), (210, .fixed 1408 false), (211, .fixed 1664 false), (218, .fixed 1792 false),
  (133, .fixed 176 false), (140, .fixed 304 false), (142, .fixed 560 false), (140, .fixed 1072 false), (168, .fixed 387 false),
  (172, .fixed 389 false), (172, .fixed 390 false), (172, .fixed 393 false), (172, .fixed 394 false), (177, .fixed 396 false),
  (169, .fixed 643 false), (174, .fixed 645 false), (174, .fixed 646 false), (174, .fixed 649 false), (174, .fixed 650 false),
  (178, .fixed 652 false), (178, .fixed 771 false), (183, .fixed 773 false), (183, .fixed 774 false), (183, .fixed 777 false),
  (183, .fixed 778 false), (188, .fixed 780 false), (168, .fixed 1155 false), (172, .fixed 1157 false), (172, .fixed 1158 false),
  (172, .fixed 1161 false), (172, .fixed 1162 false), (177, .fixed 1164 false), (177, .fixed 1283 false), (181, .fixed 1285 false),
  (181, .fixed 1286 false), (181, .fixed 1289 false), (181, .fixed 1290 false), (186, .fixed 1292 false), (178, .fixed 1539 false),
  (183, .fixed 1541 false), (183, .fixed 1542 false), (183, .fixed 1545 false), (183, .fixed 1546 false), (188, .fixed 1548 false),
  (7351, .fixed 163 true)]

def sixTree17Node18 : ShapeUnsat 11 sixTree17Shape sixTree17Fix18 :=
  .leaf sixTree17Combo18 (lpPass_from_elevenFast sixTree17Shape (shapeKnown 11 sixTree17Shape) sixTree17Fix18
    sixTree17Combo18 sixTree17Slots sixTree17Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree17Node18

end UnionClosedBoundary.FiniteMask
