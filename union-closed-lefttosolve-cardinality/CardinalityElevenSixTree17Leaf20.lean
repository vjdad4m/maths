import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree17Combo20 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (8, .score 3), (32, .score 5),
  (16, .score 7), (8, .score 8), (7, .score 9), (7, .score 10), (6, .union 46 45),
  (235, .union 176 15), (17, .union 176 39), (9, .union 176 43), (82, .union 176 51), (82, .union 176 53),
  (79, .union 176 54), (9, .union 176 55), (74, .union 176 57), (71, .union 176 58), (71, .union 176 60),
  (75, .union 176 62), (120, .union 176 135), (153, .union 176 139), (153, .union 176 141), (150, .union 176 142),
  (96, .union 176 143), (235, .union 263 176), (227, .union 267 176), (227, .union 269 176), (224, .union 270 176),
  (187, .union 271 176), (9, .union 291 176), (9, .union 293 176), (6, .union 294 176), (2, .union 297 176),
  (40, .union 304 135), (74, .union 305 176), (71, .union 306 176), (71, .union 308 176), (64, .union 312 176),
  (153, .union 387 176), (153, .union 389 176), (150, .union 390 176), (96, .union 391 176), (146, .union 393 176),
  (143, .union 394 176), (87, .union 395 176), (143, .union 396 176), (87, .union 397 176), (84, .union 398 176),
  (245, .union 519 176), (238, .union 523 176), (238, .union 525 176), (235, .union 526 176), (200, .union 527 176),
  (19, .union 547 176), (19, .union 549 176), (17, .union 550 176), (12, .union 553 176), (9, .union 554 176),
  (9, .union 556 176), (85, .union 561 176), (82, .union 562 176), (82, .union 564 176), (9, .union 566 176),
  (74, .union 568 176), (164, .union 643 176), (164, .union 645 176), (161, .union 646 176), (109, .union 647 176),
  (156, .union 649 176), (153, .union 650 176), (100, .union 651 176), (153, .union 652 176), (100, .union 653 176),
  (96, .union 654 176), (13, .union 655 563), (238, .union 771 176), (238, .union 773 176), (235, .union 774 176),
  (200, .union 775 176), (230, .union 777 176), (227, .union 778 176), (191, .union 779 176), (227, .union 780 176),
  (191, .union 781 176), (187, .union 782 176), (122, .union 783 176), (12, .union 801 176), (9, .union 802 176),
  (9, .union 804 176), (2, .union 808 176), (74, .union 816 176), (4, .union 817 176), (156, .union 897 176),
  (153, .union 898 176), (100, .union 899 176), (153, .union 900 176), (100, .union 901 176), (96, .union 902 176),
  (146, .union 904 176), (91, .union 905 176), (87, .union 906 176), (4, .union 907 903), (87, .union 908 176),
  (245, .union 1031 176), (267, .union 1035 176), (238, .union 1037 176), (235, .union 1038 176), (200, .union 1039 176),
  (19, .union 1059 176), (19, .union 1061 176), (17, .union 1062 176), (12, .union 1065 176), (9, .union 1066 176),
  (9, .union 1068 176), (85, .union 1073 176), (82, .union 1074 176), (13, .union 1075 176), (82, .union 1076 176),
  (13, .union 1077 176), (74, .union 1080 176), (4, .union 1081 176), (164, .union 1155 176), (164, .union 1157 176),
  (161, .union 1158 176), (109, .union 1159 176), (156, .union 1161 176), (153, .union 1162 176), (100, .union 1163 176),
  (140, .union 1164 176), (13, .union 1164 565), (100, .union 1165 176), (96, .union 1166 176), (238, .union 1283 176),
  (238, .union 1285 176), (235, .union 1286 176), (200, .union 1287 176), (230, .union 1289 176), (227, .union 1290 176),
  (191, .union 1291 176), (227, .union 1292 176), (191, .union 1293 176), (187, .union 1294 176), (122, .union 1295 176),
  (12, .union 1313 176), (9, .union 1314 176), (9, .union 1316 176), (2, .union 1320 176), (74, .union 1328 176),
  (4, .union 1329 176), (156, .union 1409 176), (153, .union 1410 176), (100, .union 1411 176), (153, .union 1412 176),
  (100, .union 1413 176), (96, .union 1414 176), (58, .union 1416 560), (4, .union 1416 569), (69, .union 1416 1072),
  (15, .union 1416 1167), (91, .union 1417 176), (87, .union 1418 176), (87, .union 1420 176), (3, .union 1539 45),
  (245, .union 1539 176), (237, .union 1541 176), (11, .union 1541 1072), (245, .union 1542 176), (213, .union 1543 176),
  (241, .union 1545 176), (238, .union 1546 176), (203, .union 1547 176), (238, .union 1548 176), (203, .union 1549 176),
  (200, .union 1550 176), (137, .union 1551 176), (22, .union 1569 176), (19, .union 1570 176), (19, .union 1572 176),
  (85, .union 1584 176), (16, .union 1585 176), (13, .union 1586 176), (13, .union 1588 176), (163, .union 1665 176),
  (3, .union 1665 1576), (164, .union 1666 176), (104, .union 1667 176), (5, .union 1667 1078), (4, .union 1667 1592),
  (164, .union 1668 176), (113, .union 1669 176), (109, .union 1670 176), (6, .union 1671 176), (24, .union 1671 1072),
  (156, .union 1672 176), (104, .union 1673 176), (100, .union 1674 176), (19, .union 1675 176), (100, .union 1676 176),
  (19, .union 1677 176), (15, .union 1678 176), (189, .union 1793 176), (51, .union 1793 560), (238, .union 1794 176),
  (203, .union 1795 176), (202, .union 1796 176), (36, .union 1796 304), (203, .union 1797 176), (200, .union 1798 176),
  (137, .union 1799 176), (230, .union 1800 176), (194, .union 1801 176), (191, .union 1802 176), (126, .union 1803 176),
  (191, .union 1804 176), (126, .union 1805 176), (122, .union 1806 176), (12, .union 1824 560), (16, .union 1840 176),
  (156, .union 1920 176), (104, .union 1921 176), (100, .union 1922 176), (19, .union 1923 304), (100, .union 1924 176),
  (19, .union 1925 176), (6, .union 1926 1072), (9, .union 1926 1576), (91, .union 1928 176), (8, .union 1929 176),
  (4, .union 1930 176), (4, .union 1932 560), (180, .union 1984 176), (113, .union 1985 176), (109, .union 1986 176),
  (14, .union 1987 304), (109, .union 1988 176), (14, .union 1989 1072), (5, .union 1990 304), (4, .union 1990 1078),
  (98, .union 1992 176), (2, .union 1993 304), (1100, .known 2047), (855, .known 2046), (848, .known 2045),
  (848, .known 2043), (831, .known 2039), (1000, .known 2031), (1000, .known 1983), (187, .fixed 131 false),
  (187, .fixed 133 false), (184, .fixed 134 false), (181, .fixed 137 false), (179, .fixed 138 false), (179, .fixed 140 false),
  (244, .fixed 259 false), (244, .fixed 261 false), (242, .fixed 262 false), (239, .fixed 265 false), (236, .fixed 266 false),
  (236, .fixed 268 false), (253, .fixed 515 false), (253, .fixed 517 false), (250, .fixed 518 false), (247, .fixed 521 false),
  (244, .fixed 522 false), (244, .fixed 524 false), (253, .fixed 1027 false), (253, .fixed 1029 false), (250, .fixed 1030 false),
  (247, .fixed 1033 false), (244, .fixed 1034 false), (244, .fixed 1036 false), (181, .fixed 385 false), (179, .fixed 386 false),
  (179, .fixed 388 false), (173, .fixed 392 false), (189, .fixed 641 false), (187, .fixed 642 false), (187, .fixed 644 false),
  (181, .fixed 648 false), (247, .fixed 769 false), (244, .fixed 770 false), (244, .fixed 772 false), (239, .fixed 776 false),
  (189, .fixed 1153 false), (187, .fixed 1154 false), (187, .fixed 1156 false), (181, .fixed 1160 false), (247, .fixed 1281 false),
  (244, .fixed 1282 false), (244, .fixed 1284 false), (239, .fixed 1288 false), (255, .fixed 1537 false), (253, .fixed 1538 false),
  (253, .fixed 1540 false), (247, .fixed 1544 false), (11, .fixed 161 false), (9, .fixed 162 false), (9, .fixed 164 false),
  (3, .fixed 168 false), (69, .fixed 289 false), (67, .fixed 290 false), (67, .fixed 292 false), (61, .fixed 296 false),
  (77, .fixed 545 false), (75, .fixed 546 false), (75, .fixed 548 false), (69, .fixed 552 false), (77, .fixed 1057 false),
  (75, .fixed 1058 false), (75, .fixed 1060 false), (69, .fixed 1064 false), (75, .fixed 35 false), (75, .fixed 37 false),
  (72, .fixed 38 false), (69, .fixed 41 false), (67, .fixed 42 false), (67, .fixed 44 false), (3, .fixed 416 false),
  (11, .fixed 672 false), (69, .fixed 800 false), (11, .fixed 1184 false), (69, .fixed 1312 false), (77, .fixed 1568 false),
  (250, .fixed 7 false), (244, .fixed 11 false), (244, .fixed 13 false), (242, .fixed 14 false), (125, .fixed 49 false),
  (123, .fixed 50 false), (123, .fixed 52 false), (117, .fixed 56 false), (181, .fixed 896 false), (181, .fixed 1408 false),
  (189, .fixed 1664 false), (247, .fixed 1792 false), (24630, .fixed 176 true)]

def sixTree17Node20 : ShapeUnsat 11 sixTree17Shape sixTree17Fix20 :=
  .leaf sixTree17Combo20 (lpPass_from_elevenFast sixTree17Shape (shapeKnown 11 sixTree17Shape) sixTree17Fix20
    sixTree17Combo20 sixTree17Slots sixTree17Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree17Node20

end UnionClosedBoundary.FiniteMask
