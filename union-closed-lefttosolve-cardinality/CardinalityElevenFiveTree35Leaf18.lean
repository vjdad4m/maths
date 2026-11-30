import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo18 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (22, .score 4), (19, .score 5),
  (18, .score 7), (7, .score 8), (7, .score 9), (7, .score 10), (99, .union 56 7),
  (7, .union 135 23), (16, .union 135 56), (101, .union 176 7), (98, .union 176 39), (67, .union 176 50),
  (9, .union 176 51), (67, .union 176 52), (9, .union 176 53), (9, .union 176 54), (72, .union 176 57),
  (118, .union 176 58), (72, .union 176 60), (130, .union 176 135), (22, .union 176 147), (22, .union 176 149),
  (22, .union 176 150), (44, .union 176 163), (44, .union 176 165), (44, .union 176 166), (250, .union 263 176),
  (67, .union 275 49), (52, .union 275 176), (119, .union 277 176), (102, .union 278 176), (58, .union 279 176),
  (140, .union 291 176), (140, .union 293 176), (74, .union 294 176), (84, .union 295 176), (67, .union 304 294),
  (9, .union 305 176), (9, .union 306 176), (9, .union 308 176), (72, .union 312 176), (137, .union 387 176),
  (70, .union 389 176), (153, .union 390 176), (100, .union 391 176), (22, .union 401 176), (22, .union 402 176),
  (22, .union 404 176), (44, .union 417 176), (44, .union 418 176), (44, .union 420 176), (250, .union 519 176),
  (94, .union 531 176), (111, .union 533 176), (119, .union 534 176), (58, .union 535 176), (140, .union 547 176),
  (106, .union 549 176), (140, .union 550 176), (84, .union 551 176), (17, .union 560 387), (9, .union 561 176),
  (9, .union 562 176), (9, .union 564 176), (72, .union 568 176), (95, .union 643 176), (25, .union 643 531),
  (112, .union 645 176), (8, .union 645 533), (34, .union 645 549), (70, .union 646 176), (100, .union 647 176),
  (22, .union 657 176), (22, .union 658 176), (22, .union 660 176), (44, .union 673 176), (44, .union 674 176),
  (44, .union 676 176), (250, .union 771 176), (250, .union 773 176), (250, .union 774 176), (218, .union 775 176),
  (77, .union 785 176), (119, .union 786 176), (25, .union 787 176), (119, .union 788 176), (58, .union 789 176),
  (58, .union 790 176), (140, .union 801 176), (140, .union 802 176), (84, .union 803 176), (74, .union 804 176),
  (84, .union 805 176), (84, .union 806 176), (9, .union 816 176), (112, .union 897 176), (82, .union 898 23),
  (70, .union 898 176), (100, .union 899 176), (137, .union 900 176), (17, .union 900 278), (100, .union 901 176),
  (100, .union 902 176), (19, .union 903 787), (22, .union 912 176), (44, .union 928 176), (250, .union 1031 176),
  (119, .union 1043 176), (94, .union 1045 176), (77, .union 1046 176), (30, .union 1047 176), (83, .union 1059 176),
  (58, .union 1059 804), (140, .union 1061 176), (140, .union 1062 176), (84, .union 1063 176), (42, .union 1072 785),
  (25, .union 1072 1045), (9, .union 1073 176), (9, .union 1074 176), (9, .union 1076 176), (72, .union 1080 176),
  (128, .union 1155 176), (95, .union 1157 176), (1, .union 1157 898), (112, .union 1158 176), (42, .union 1158 1046),
  (100, .union 1159 176), (22, .union 1169 176), (22, .union 1170 176), (22, .union 1172 176), (44, .union 1185 176),
  (44, .union 1186 176), (44, .union 1188 176), (250, .union 1283 176), (250, .union 1285 176), (250, .union 1286 176),
  (218, .union 1287 176), (77, .union 1297 176), (41, .union 1297 897), (35, .union 1298 176), (26, .union 1298 1155),
  (58, .union 1298 1157), (58, .union 1299 176), (111, .union 1300 176), (58, .union 1301 176), (58, .union 1302 176),
  (140, .union 1313 176), (140, .union 1314 176), (84, .union 1315 176), (106, .union 1316 176), (84, .union 1317 176),
  (84, .union 1318 176), (9, .union 1328 176), (42, .union 1409 39), (111, .union 1409 176), (153, .union 1410 176),
  (100, .union 1411 176), (112, .union 1412 176), (8, .union 1412 1300), (34, .union 1412 1316), (100, .union 1413 176),
  (100, .union 1414 176), (19, .union 1415 176), (22, .union 1424 176), (44, .union 1440 176), (250, .union 1539 176),
  (250, .union 1541 176), (250, .union 1542 176), (218, .union 1543 176), (35, .union 1553 176), (83, .union 1553 646),
  (119, .union 1554 176), (58, .union 1555 176), (35, .union 1556 176), (50, .union 1556 560), (33, .union 1556 643),
  (58, .union 1557 176), (58, .union 1558 176), (140, .union 1569 176), (140, .union 1570 176), (84, .union 1571 176),
  (140, .union 1572 176), (84, .union 1573 176), (84, .union 1574 176), (9, .union 1584 804), (153, .union 1665 176),
  (70, .union 1666 176), (83, .union 1666 389), (100, .union 1667 176), (153, .union 1668 176), (100, .union 1669 176),
  (100, .union 1670 176), (19, .union 1671 176), (22, .union 1680 176), (44, .union 1696 176), (250, .union 1793 176),
  (250, .union 1794 176), (218, .union 1795 176), (250, .union 1796 176), (218, .union 1797 176), (218, .union 1798 176),
  (158, .union 1799 176), (29, .union 1808 23), (90, .union 1808 176), (58, .union 1809 176), (58, .union 1810 176),
  (58, .union 1812 176), (54, .union 1824 7), (86, .union 1824 176), (84, .union 1825 176), (84, .union 1826 176),
  (84, .union 1828 176), (153, .union 1920 176), (100, .union 1921 176), (100, .union 1922 176), (19, .union 1923 176),
  (100, .union 1924 176), (19, .union 1925 176), (19, .union 1926 176), (176, .union 1984 176), (109, .union 1985 176),
  (109, .union 1986 176), (14, .union 1987 787), (109, .union 1988 176), (14, .union 1989 1047), (14, .union 1990 1047),
  (1100, .known 2047), (854, .known 2046), (854, .known 2045), (854, .known 2043), (1000, .known 2039),
  (1000, .known 1983), (77, .fixed 145 false), (77, .fixed 146 false), (77, .fixed 148 false), (94, .fixed 161 false),
  (94, .fixed 162 false), (94, .fixed 164 false), (152, .fixed 273 false), (152, .fixed 274 false), (152, .fixed 276 false),
  (169, .fixed 289 false), (169, .fixed 290 false), (169, .fixed 292 false), (152, .fixed 529 false), (152, .fixed 530 false),
  (152, .fixed 532 false), (169, .fixed 545 false), (169, .fixed 546 false), (169, .fixed 548 false), (152, .fixed 1041 false),
  (152, .fixed 1042 false), (152, .fixed 1044 false), (169, .fixed 1057 false), (169, .fixed 1058 false), (169, .fixed 1060 false),
  (179, .fixed 385 false), (179, .fixed 386 false), (179, .fixed 388 false), (179, .fixed 641 false), (179, .fixed 642 false),
  (179, .fixed 644 false), (254, .fixed 769 false), (254, .fixed 770 false), (254, .fixed 772 false), (179, .fixed 1153 false),
  (179, .fixed 1154 false), (179, .fixed 1156 false), (254, .fixed 1281 false), (254, .fixed 1282 false), (254, .fixed 1284 false),
  (254, .fixed 1537 false), (254, .fixed 1538 false), (254, .fixed 1540 false), (179, .fixed 131 false), (179, .fixed 133 false),
  (179, .fixed 134 false), (254, .fixed 259 false), (254, .fixed 261 false), (254, .fixed 262 false), (254, .fixed 515 false),
  (254, .fixed 517 false), (254, .fixed 518 false), (254, .fixed 1027 false), (254, .fixed 1029 false), (254, .fixed 1030 false),
  (77, .fixed 400 false), (94, .fixed 416 false), (77, .fixed 656 false), (94, .fixed 672 false), (152, .fixed 784 false),
  (169, .fixed 800 false), (77, .fixed 1168 false), (94, .fixed 1184 false), (152, .fixed 1296 false), (169, .fixed 1312 false),
  (152, .fixed 1552 false), (169, .fixed 1568 false), (152, .fixed 19 false), (152, .fixed 21 false), (152, .fixed 22 false),
  (169, .fixed 35 false), (169, .fixed 37 false), (169, .fixed 38 false), (179, .fixed 896 false), (179, .fixed 1408 false),
  (179, .fixed 1664 false), (254, .fixed 1792 false), (17696, .fixed 176 true)]

def fiveTree35Node18 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix18 :=
  .leaf fiveTree35Combo18 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix18
    fiveTree35Combo18 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node18

end UnionClosedBoundary.FiniteMask
