import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree17Combo22 : ShapeLPCombo 11 := [
  (15, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (32, .score 5),
  (8, .score 7), (8, .score 8), (8, .score 9), (8, .score 10), (169, .union 49 15),
  (14, .union 49 46), (79, .union 54 49), (78, .union 58 49), (78, .union 60 49), (158, .union 135 49),
  (159, .union 139 49), (159, .union 141 49), (227, .union 142 49), (102, .union 143 49), (4, .union 170 49),
  (10, .union 176 57), (6, .union 176 62), (1, .union 177 56), (69, .union 178 49), (69, .union 180 49),
  (70, .union 184 49), (166, .union 263 49), (183, .union 267 49), (187, .union 269 49), (235, .union 270 49),
  (112, .union 271 49), (11, .union 294 49), (12, .union 298 49), (12, .union 300 49), (4, .union 304 53),
  (2, .union 305 57), (7, .union 305 176), (77, .union 306 49), (77, .union 308 49), (78, .union 312 49),
  (4, .union 314 49), (156, .union 387 49), (131, .union 389 49), (224, .union 390 49), (99, .union 391 49),
  (157, .union 393 49), (225, .union 394 49), (100, .union 395 49), (225, .union 396 49), (100, .union 397 49),
  (184, .union 398 49), (1, .union 418 49), (1, .union 420 49), (2, .union 424 49), (67, .union 432 49),
  (166, .union 519 49), (167, .union 523 49), (187, .union 525 49), (235, .union 526 49), (112, .union 527 49),
  (12, .union 554 49), (12, .union 556 49), (4, .union 560 53), (9, .union 561 50), (77, .union 562 49),
  (77, .union 564 49), (78, .union 568 49), (156, .union 643 49), (156, .union 645 49), (224, .union 646 49),
  (99, .union 647 49), (157, .union 649 49), (225, .union 650 49), (100, .union 651 49), (225, .union 652 49),
  (100, .union 653 49), (184, .union 654 49), (1, .union 674 49), (1, .union 676 49), (2, .union 680 49),
  (67, .union 688 49), (164, .union 771 49), (164, .union 773 49), (232, .union 774 49), (108, .union 775 49),
  (165, .union 777 49), (233, .union 778 49), (110, .union 779 49), (233, .union 780 49), (110, .union 781 49),
  (193, .union 782 49), (25, .union 783 49), (9, .union 802 49), (9, .union 804 49), (10, .union 808 49),
  (75, .union 816 49), (1, .union 824 49), (218, .union 896 49), (18, .union 896 52), (37, .union 897 52),
  (2, .union 897 53), (46, .union 897 56), (14, .union 897 399), (222, .union 898 49), (96, .union 899 49),
  (222, .union 900 49), (96, .union 901 49), (180, .union 902 49), (223, .union 904 49), (98, .union 905 49),
  (181, .union 906 49), (2, .union 907 572), (9, .union 907 903), (181, .union 908 49), (110, .union 910 49),
  (166, .union 1031 49), (167, .union 1035 49), (167, .union 1037 49), (235, .union 1038 49), (112, .union 1039 49),
  (11, .union 1062 49), (12, .union 1066 49), (12, .union 1068 49), (4, .union 1073 51), (2, .union 1073 56),
  (77, .union 1074 49), (77, .union 1076 49), (78, .union 1080 49), (4, .union 1084 304), (156, .union 1155 49),
  (156, .union 1157 49), (224, .union 1158 49), (99, .union 1159 49), (157, .union 1161 49), (225, .union 1162 49),
  (100, .union 1163 49), (225, .union 1164 49), (100, .union 1165 49), (184, .union 1166 49), (1, .union 1186 49),
  (1, .union 1188 49), (2, .union 1192 49), (67, .union 1200 49), (164, .union 1283 49), (164, .union 1285 49),
  (232, .union 1286 49), (108, .union 1287 49), (165, .union 1289 49), (233, .union 1290 49), (110, .union 1291 49),
  (233, .union 1292 49), (110, .union 1293 49), (193, .union 1294 49), (25, .union 1295 49), (9, .union 1313 49),
  (9, .union 1314 49), (9, .union 1316 49), (10, .union 1320 49), (75, .union 1328 49), (1, .union 1336 49),
  (218, .union 1408 49), (4, .union 1408 56), (12, .union 1408 176), (2, .union 1408 572), (6, .union 1409 51),
  (46, .union 1409 56), (41, .union 1409 560), (14, .union 1409 1167), (222, .union 1410 49), (96, .union 1411 49),
  (222, .union 1412 49), (96, .union 1413 49), (180, .union 1414 49), (9, .union 1415 566), (223, .union 1416 49),
  (98, .union 1417 49), (181, .union 1418 49), (4, .union 1419 563), (181, .union 1420 49), (11, .union 1421 49),
  (110, .union 1422 49), (164, .union 1539 49), (164, .union 1541 49), (232, .union 1542 49), (108, .union 1543 49),
  (165, .union 1545 49), (233, .union 1546 49), (110, .union 1547 49), (233, .union 1548 49), (110, .union 1549 49),
  (193, .union 1550 49), (25, .union 1551 389), (9, .union 1570 49), (9, .union 1572 49), (10, .union 1576 49),
  (75, .union 1584 49), (172, .union 1664 49), (51, .union 1664 304), (12, .union 1664 1072), (45, .union 1665 49),
  (50, .union 1665 50), (50, .union 1665 52), (2, .union 1665 1078), (4, .union 1665 1082), (1, .union 1665 1592),
  (222, .union 1666 49), (96, .union 1667 49), (222, .union 1668 49), (96, .union 1669 49), (180, .union 1670 49),
  (7, .union 1671 304), (2, .union 1671 1073), (223, .union 1672 49), (98, .union 1673 49), (181, .union 1674 49),
  (11, .union 1675 304), (181, .union 1676 49), (11, .union 1677 304), (110, .union 1678 49), (140, .union 1792 49),
  (46, .union 1792 50), (12, .union 1792 56), (44, .union 1792 176), (66, .union 1793 49), (19, .union 1793 50),
  (19, .union 1793 52), (15, .union 1793 56), (2, .union 1793 58), (2, .union 1793 60), (3, .union 1793 166),
  (4, .union 1793 172), (2, .union 1793 310), (11, .union 1793 550), (15, .union 1793 897), (2, .union 1793 1665),
  (230, .union 1794 49), (106, .union 1795 49), (230, .union 1796 49), (106, .union 1797 49), (190, .union 1798 49),
  (21, .union 1799 49), (231, .union 1800 49), (107, .union 1801 49), (191, .union 1802 49), (22, .union 1803 49),
  (191, .union 1804 49), (22, .union 1805 49), (121, .union 1806 49), (4, .union 1824 316), (4, .union 1824 570),
  (220, .union 1920 49), (111, .union 1921 49), (178, .union 1922 49), (7, .union 1923 49), (178, .union 1924 49),
  (7, .union 1925 49), (106, .union 1926 49), (179, .union 1928 49), (8, .union 1929 49), (107, .union 1930 49),
  (107, .union 1932 49), (258, .union 1984 49), (102, .union 1985 49), (201, .union 1986 49), (201, .union 1988 49),
  (38, .union 1990 176), (34, .union 1990 304), (42, .union 1990 1409), (202, .union 1992 49), (2, .union 1993 560),
  (110, .union 1994 1072), (6, .union 1994 1409), (75, .union 1996 560), (40, .union 1996 897), (1100, .known 2047),
  (686, .known 2046), (846, .known 2045), (846, .known 2043), (849, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (185, .fixed 131 false), (185, .fixed 133 false), (238, .fixed 134 false), (186, .fixed 137 false),
  (239, .fixed 138 false), (239, .fixed 140 false), (191, .fixed 259 false), (191, .fixed 261 false), (245, .fixed 262 false),
  (192, .fixed 265 false), (245, .fixed 266 false), (245, .fixed 268 false), (191, .fixed 515 false), (191, .fixed 517 false),
  (245, .fixed 518 false), (192, .fixed 521 false), (245, .fixed 522 false), (245, .fixed 524 false), (191, .fixed 1027 false),
  (191, .fixed 1029 false), (245, .fixed 1030 false), (192, .fixed 1033 false), (245, .fixed 1034 false), (245, .fixed 1036 false),
  (184, .fixed 385 false), (237, .fixed 386 false), (237, .fixed 388 false), (238, .fixed 392 false), (184, .fixed 641 false),
  (237, .fixed 642 false), (237, .fixed 644 false), (238, .fixed 648 false), (190, .fixed 769 false), (243, .fixed 770 false),
  (243, .fixed 772 false), (244, .fixed 776 false), (184, .fixed 1153 false), (237, .fixed 1154 false), (237, .fixed 1156 false),
  (238, .fixed 1160 false), (190, .fixed 1281 false), (243, .fixed 1282 false), (243, .fixed 1284 false), (244, .fixed 1288 false),
  (190, .fixed 1537 false), (243, .fixed 1538 false), (243, .fixed 1540 false), (244, .fixed 1544 false), (12, .fixed 161 false),
  (65, .fixed 162 false), (65, .fixed 164 false), (66, .fixed 168 false), (18, .fixed 289 false), (71, .fixed 290 false),
  (71, .fixed 292 false), (72, .fixed 296 false), (18, .fixed 545 false), (71, .fixed 546 false), (71, .fixed 548 false),
  (72, .fixed 552 false), (18, .fixed 1057 false), (71, .fixed 1058 false), (71, .fixed 1060 false), (72, .fixed 1064 false),
  (19, .fixed 35 false), (19, .fixed 37 false), (73, .fixed 38 false), (20, .fixed 41 false), (73, .fixed 42 false),
  (73, .fixed 44 false), (63, .fixed 416 false), (63, .fixed 672 false), (70, .fixed 800 false), (63, .fixed 1184 false),
  (70, .fixed 1312 false), (70, .fixed 1568 false), (193, .fixed 7 false), (194, .fixed 11 false), (194, .fixed 13 false),
  (247, .fixed 14 false), (24973, .fixed 49 true)]

def sixTree17Node22 : ShapeUnsat 11 sixTree17Shape sixTree17Fix22 :=
  .leaf sixTree17Combo22 (lpPass_from_elevenFast sixTree17Shape (shapeKnown 11 sixTree17Shape) sixTree17Fix22
    sixTree17Combo22 sixTree17Slots sixTree17Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree17Node22

end UnionClosedBoundary.FiniteMask
