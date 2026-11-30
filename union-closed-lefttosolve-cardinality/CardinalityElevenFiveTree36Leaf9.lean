import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree36Combo9 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (13, .score 4), (9, .score 5),
  (9, .score 6), (9, .score 8), (7, .score 9), (9, .score 10), (121, .union 54 7),
  (38, .union 83 7), (41, .union 85 7), (41, .union 86 7), (74, .union 99 7), (5, .union 102 7),
  (90, .union 113 7), (89, .union 114 7), (90, .union 116 7), (221, .union 120 7), (52, .union 121 7),
  (46, .union 122 7), (47, .union 122 121), (45, .union 124 102), (4, .union 263 71), (42, .union 275 7),
  (42, .union 277 7), (36, .union 278 7), (6, .union 278 122), (75, .union 293 7), (4, .union 294 7),
  (91, .union 305 7), (87, .union 306 7), (91, .union 308 7), (75, .union 323 7), (91, .union 337 7),
  (91, .union 338 7), (87, .union 340 7), (124, .union 354 7), (96, .union 356 7), (140, .union 368 7),
  (160, .union 376 7), (57, .union 531 326), (57, .union 533 7), (45, .union 534 7), (12, .union 534 353),
  (61, .union 550 7), (106, .union 561 7), (36, .union 562 7), (106, .union 564 7), (61, .union 579 7),
  (1, .union 579 547), (1, .union 581 549), (53, .union 581 562), (36, .union 593 7), (106, .union 594 7),
  (106, .union 596 7), (60, .union 609 7), (139, .union 610 7), (1, .union 612 582), (155, .union 624 7),
  (178, .union 632 7), (44, .union 771 609), (60, .union 773 7), (4, .union 773 612), (70, .union 774 593),
  (21, .union 774 612), (106, .union 785 7), (61, .union 786 7), (5, .union 786 612), (41, .union 786 771),
  (79, .union 788 7), (27, .union 788 773), (140, .union 801 7), (24, .union 802 579), (58, .union 804 7),
  (4, .union 804 579), (36, .union 804 609), (155, .union 816 7), (140, .union 833 7), (58, .union 834 7),
  (53, .union 834 612), (58, .union 836 549), (17, .union 836 562), (155, .union 848 7), (19, .union 849 7),
  (8, .union 850 550), (8, .union 852 547), (11, .union 852 850), (189, .union 864 7), (60, .union 865 7),
  (60, .union 866 7), (60, .union 868 7), (79, .union 880 7), (26, .union 1031 353), (42, .union 1043 7),
  (42, .union 1045 7), (36, .union 1046 7), (6, .union 1046 771), (75, .union 1059 325), (34, .union 1061 7),
  (22, .union 1061 804), (44, .union 1062 7), (31, .union 1062 836), (91, .union 1073 7), (87, .union 1074 7),
  (4, .union 1074 836), (91, .union 1076 7), (4, .union 1091 7), (29, .union 1091 834), (56, .union 1093 612),
  (19, .union 1093 1061), (75, .union 1094 7), (91, .union 1105 7), (89, .union 1106 7), (89, .union 1108 7),
  (2, .union 1108 1106), (96, .union 1121 7), (23, .union 1121 263), (2, .union 1121 294), (19, .union 1122 102),
  (124, .union 1124 7), (140, .union 1136 7), (160, .union 1144 7), (2, .union 1283 7), (68, .union 1283 101),
  (6, .union 1283 102), (76, .union 1286 7), (88, .union 1297 7), (92, .union 1298 7), (88, .union 1300 7),
  (3, .union 1300 1297), (125, .union 1313 7), (29, .union 1314 7), (1, .union 1314 99), (66, .union 1316 7),
  (141, .union 1328 7), (95, .union 1345 7), (125, .union 1346 7), (18, .union 1348 1345), (141, .union 1360 7),
  (174, .union 1376 7), (60, .union 1539 7), (59, .union 1541 1316), (12, .union 1541 1345), (3, .union 1542 83),
  (1, .union 1542 114), (70, .union 1542 294), (33, .union 1553 7), (22, .union 1553 71), (51, .union 1553 1348),
  (106, .union 1554 7), (106, .union 1556 7), (124, .union 1569 7), (16, .union 1569 1314), (74, .union 1570 7),
  (4, .union 1572 306), (105, .union 1572 1122), (27, .union 1572 1348), (155, .union 1584 7), (19, .union 1585 7),
  (7, .union 1601 101), (75, .union 1601 291), (19, .union 1601 1588), (140, .union 1602 7), (58, .union 1604 7),
  (76, .union 1604 1285), (4, .union 1604 1572), (155, .union 1616 7), (19, .union 1617 1378), (1, .union 1618 1361),
  (18, .union 1618 1392), (19, .union 1620 7), (189, .union 1632 7), (60, .union 1633 7), (60, .union 1634 7),
  (64, .union 1636 7), (79, .union 1648 7), (84, .union 1656 7), (89, .union 1793 7), (52, .union 1793 1570),
  (108, .union 1794 7), (4, .union 1794 340), (28, .union 1794 356), (1, .union 1795 1378), (55, .union 1796 124),
  (86, .union 1796 353), (1, .union 1797 1364), (1, .union 1798 1392), (156, .union 1808 7), (20, .union 1809 1541),
  (20, .union 1810 7), (20, .union 1812 7), (190, .union 1824 7), (61, .union 1825 7), (61, .union 1826 7),
  (61, .union 1828 7), (80, .union 1840 7), (190, .union 1856 7), (61, .union 1857 7), (61, .union 1858 7),
  (61, .union 1860 7), (80, .union 1872 7), (121, .union 1888 7), (235, .union 1920 7), (36, .union 1920 581),
  (41, .union 1921 51), (17, .union 1921 326), (82, .union 1921 547), (1, .union 1921 579), (20, .union 1921 804),
  (26, .union 1922 39), (90, .union 1922 582), (30, .union 1922 836), (15, .union 1922 1348), (41, .union 1924 53),
  (116, .union 1924 802), (3, .union 1924 1121), (180, .union 1936 7), (14, .union 1937 1348), (14, .union 1938 1570),
  (14, .union 1940 519), (221, .union 1952 7), (22, .union 1953 1378), (41, .union 1953 1380), (22, .union 1954 550),
  (39, .union 1954 1601), (2, .union 1954 1604), (32, .union 1956 549), (31, .union 1956 1539), (1, .union 1968 1362),
  (42, .union 1968 1377), (1, .union 1968 1380), (42, .union 1968 1392), (221, .union 1984 7), (43, .union 1985 1091),
  (20, .union 1985 1314), (2, .union 1986 326), (61, .union 1986 1314), (27, .union 1988 519), (17, .union 1988 1542),
  (19, .union 1988 1586), (85, .union 2000 7), (133, .union 2016 7), (1100, .known 2047), (695, .known 2046),
  (695, .known 2045), (695, .known 2043), (1000, .known 2039), (1000, .known 1919), (145, .fixed 273 false),
  (145, .fixed 274 false), (145, .fixed 276 false), (171, .fixed 289 false), (171, .fixed 290 false), (171, .fixed 292 false),
  (171, .fixed 321 false), (171, .fixed 322 false), (171, .fixed 324 false), (157, .fixed 529 false), (157, .fixed 530 false),
  (157, .fixed 532 false), (183, .fixed 545 false), (183, .fixed 546 false), (183, .fixed 548 false), (183, .fixed 577 false),
  (183, .fixed 578 false), (183, .fixed 580 false), (145, .fixed 1041 false), (145, .fixed 1042 false), (145, .fixed 1044 false),
  (171, .fixed 1057 false), (171, .fixed 1058 false), (171, .fixed 1060 false), (171, .fixed 1089 false), (171, .fixed 1090 false),
  (171, .fixed 1092 false), (107, .fixed 19 false), (107, .fixed 21 false), (107, .fixed 22 false), (133, .fixed 35 false),
  (133, .fixed 37 false), (133, .fixed 38 false), (133, .fixed 67 false), (133, .fixed 69 false), (133, .fixed 70 false),
  (133, .fixed 259 false), (133, .fixed 261 false), (133, .fixed 262 false), (145, .fixed 515 false), (145, .fixed 517 false),
  (145, .fixed 518 false), (133, .fixed 1027 false), (133, .fixed 1029 false), (133, .fixed 1030 false), (145, .fixed 49 false),
  (145, .fixed 50 false), (145, .fixed 52 false), (145, .fixed 81 false), (145, .fixed 82 false), (145, .fixed 84 false),
  (171, .fixed 97 false), (171, .fixed 98 false), (171, .fixed 100 false), (184, .fixed 769 false), (184, .fixed 770 false),
  (184, .fixed 772 false), (172, .fixed 1281 false), (172, .fixed 1282 false), (172, .fixed 1284 false), (184, .fixed 1537 false),
  (184, .fixed 1538 false), (184, .fixed 1540 false), (184, .fixed 304 false), (184, .fixed 336 false), (210, .fixed 352 false),
  (195, .fixed 560 false), (195, .fixed 592 false), (221, .fixed 608 false), (196, .fixed 784 false), (222, .fixed 800 false),
  (222, .fixed 832 false), (184, .fixed 1072 false), (184, .fixed 1104 false), (210, .fixed 1120 false), (184, .fixed 1296 false),
  (210, .fixed 1312 false), (210, .fixed 1344 false), (196, .fixed 1552 false), (222, .fixed 1568 false), (222, .fixed 1600 false),
  (183, .fixed 112 false), (222, .fixed 1792 false), (11528, .fixed 7 true)]

def fiveTree36Node9 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix9 :=
  .leaf fiveTree36Combo9 (lpPass_from_binaryGeneric fiveTree36Shape (shapeKnown 11 fiveTree36Shape) fiveTree36Fix9
    fiveTree36Combo9 fiveTree36Slots fiveTree36Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree36Node9

end UnionClosedBoundary.FiniteMask
