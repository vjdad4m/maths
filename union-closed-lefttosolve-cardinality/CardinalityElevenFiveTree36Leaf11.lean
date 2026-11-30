import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree36Combo11 : ShapeLPCombo 11 := [
  (6, .score 0), (6, .score 1), (6, .score 2), (19, .score 4), (19, .score 5),
  (8, .score 6), (19, .score 8), (9, .score 9), (8, .score 10), (14, .union 263 23),
  (14, .union 263 39), (197, .union 304 7), (29, .union 304 23), (53, .union 304 51), (53, .union 304 53),
  (53, .union 304 54), (266, .union 304 71), (150, .union 304 83), (150, .union 304 85), (150, .union 304 86),
  (70, .union 304 87), (150, .union 304 99), (150, .union 304 101), (150, .union 304 102), (107, .union 304 103),
  (79, .union 304 112), (33, .union 304 113), (33, .union 304 114), (33, .union 304 116), (87, .union 304 120),
  (30, .union 304 121), (30, .union 304 122), (30, .union 304 124), (44, .union 304 263), (51, .union 304 275),
  (51, .union 304 277), (51, .union 304 278), (51, .union 304 291), (51, .union 304 293), (51, .union 304 294),
  (127, .union 323 23), (31, .union 337 304), (31, .union 338 304), (31, .union 340 304), (31, .union 353 304),
  (31, .union 354 304), (31, .union 356 304), (261, .union 519 304), (96, .union 531 304), (48, .union 531 336),
  (141, .union 533 304), (87, .union 534 304), (58, .union 534 325), (90, .union 535 304), (10, .union 535 327),
  (145, .union 547 304), (80, .union 549 304), (145, .union 550 304), (100, .union 551 304), (75, .union 560 304),
  (28, .union 561 304), (28, .union 562 304), (28, .union 564 304), (241, .union 579 304), (241, .union 581 304),
  (241, .union 582 304), (218, .union 583 304), (144, .union 592 304), (119, .union 593 304), (124, .union 594 304),
  (76, .union 595 304), (90, .union 596 304), (76, .union 597 304), (76, .union 598 304), (90, .union 608 327),
  (20, .union 608 549), (95, .union 609 304), (6, .union 609 592), (124, .union 610 304), (76, .union 611 304),
  (124, .union 612 304), (95, .union 613 304), (76, .union 614 304), (8, .union 624 304), (14, .union 771 87),
  (66, .union 771 304), (86, .union 773 304), (40, .union 773 608), (76, .union 774 304), (28, .union 784 771),
  (45, .union 784 774), (26, .union 785 304), (26, .union 786 304), (26, .union 788 304), (16, .union 800 304),
  (45, .union 800 549), (12, .union 800 771), (26, .union 801 304), (26, .union 802 304), (26, .union 804 304),
  (60, .union 832 304), (122, .union 833 304), (87, .union 834 304), (35, .union 834 596), (73, .union 835 304),
  (122, .union 836 304), (73, .union 837 304), (73, .union 838 304), (6, .union 848 593), (6, .union 864 325),
  (241, .union 1031 304), (23, .union 1031 609), (117, .union 1043 304), (23, .union 1043 326), (10, .union 1045 304),
  (124, .union 1045 326), (148, .union 1046 304), (68, .union 1047 352), (21, .union 1047 775), (81, .union 1059 304),
  (59, .union 1059 325), (7, .union 1059 1043), (148, .union 1061 304), (109, .union 1062 304), (104, .union 1063 304),
  (22, .union 1072 771), (17, .union 1072 773), (38, .union 1072 1062), (125, .union 1073 304), (31, .union 1074 304),
  (31, .union 1076 304), (244, .union 1091 304), (244, .union 1093 304), (244, .union 1094 304), (222, .union 1095 304),
  (131, .union 1104 304), (21, .union 1104 774), (128, .union 1105 304), (128, .union 1106 304), (79, .union 1107 304),
  (128, .union 1108 304), (79, .union 1109 304), (79, .union 1110 304), (88, .union 1120 832), (79, .union 1121 304),
  (128, .union 1122 304), (79, .union 1123 304), (49, .union 1124 263), (79, .union 1124 304), (79, .union 1125 304),
  (79, .union 1126 304), (11, .union 1136 775), (2, .union 1144 304), (104, .union 1283 304), (145, .union 1285 304),
  (14, .union 1286 87), (46, .union 1286 304), (43, .union 1286 1121), (101, .union 1287 304), (34, .union 1296 263),
  (41, .union 1296 1283), (29, .union 1297 304), (29, .union 1298 304), (29, .union 1300 304), (75, .union 1312 7),
  (29, .union 1313 304), (29, .union 1314 304), (29, .union 1316 304), (77, .union 1344 304), (5, .union 1344 1121),
  (125, .union 1345 304), (77, .union 1346 304), (49, .union 1346 775), (77, .union 1347 304), (125, .union 1348 304),
  (77, .union 1349 304), (77, .union 1350 304), (9, .union 1360 1286), (9, .union 1376 263), (239, .union 1539 304),
  (239, .union 1541 304), (239, .union 1542 304), (215, .union 1543 304), (80, .union 1552 304), (68, .union 1552 1344),
  (112, .union 1553 304), (11, .union 1553 775), (122, .union 1554 304), (73, .union 1555 304), (122, .union 1556 304),
  (73, .union 1557 304), (73, .union 1558 304), (148, .union 1568 304), (122, .union 1569 304), (122, .union 1570 304),
  (73, .union 1571 304), (4, .union 1572 263), (97, .union 1572 304), (21, .union 1572 323), (73, .union 1573 304),
  (73, .union 1574 304), (6, .union 1584 775), (223, .union 1600 304), (219, .union 1601 304), (219, .union 1602 304),
  (191, .union 1603 304), (219, .union 1604 304), (191, .union 1605 304), (191, .union 1606 304), (28, .union 1616 39),
  (10, .union 1616 87), (64, .union 1616 1120), (48, .union 1617 304), (48, .union 1618 304), (48, .union 1620 304),
  (47, .union 1632 39), (46, .union 1632 304), (9, .union 1632 352), (48, .union 1633 304), (48, .union 1634 304),
  (48, .union 1636 304), (3, .union 1792 7), (80, .union 1792 39), (29, .union 1792 336), (34, .union 1792 1286),
  (106, .union 1793 304), (14, .union 1793 1047), (95, .union 1794 304), (25, .union 1794 325), (70, .union 1795 304),
  (120, .union 1796 304), (70, .union 1797 304), (104, .union 1798 304), (4, .union 1808 327), (4, .union 1824 533),
  (13, .union 1840 1045), (100, .union 1856 304), (46, .union 1857 304), (46, .union 1858 304), (46, .union 1860 304),
  (173, .union 1920 304), (136, .union 1921 304), (136, .union 1922 304), (74, .union 1923 304), (136, .union 1924 304),
  (74, .union 1925 304), (74, .union 1926 304), (111, .union 1984 304), (45, .union 1985 304), (45, .union 1986 304),
  (45, .union 1988 304), (1100, .known 2047), (875, .known 2046), (875, .known 2045), (875, .known 2043),
  (1000, .known 2039), (1000, .known 1919), (93, .fixed 273 false), (93, .fixed 274 false), (93, .fixed 276 false),
  (93, .fixed 289 false), (93, .fixed 290 false), (93, .fixed 292 false), (167, .fixed 321 false), (167, .fixed 322 false),
  (167, .fixed 324 false), (165, .fixed 529 false), (165, .fixed 530 false), (165, .fixed 532 false), (165, .fixed 545 false),
  (165, .fixed 546 false), (165, .fixed 548 false), (240, .fixed 577 false), (240, .fixed 578 false), (240, .fixed 580 false),
  (167, .fixed 1041 false), (167, .fixed 1042 false), (167, .fixed 1044 false), (167, .fixed 1057 false), (167, .fixed 1058 false),
  (167, .fixed 1060 false), (242, .fixed 1089 false), (242, .fixed 1090 false), (242, .fixed 1092 false), (185, .fixed 19 false),
  (185, .fixed 21 false), (185, .fixed 22 false), (185, .fixed 35 false), (185, .fixed 37 false), (185, .fixed 38 false),
  (260, .fixed 67 false), (260, .fixed 69 false), (260, .fixed 70 false), (183, .fixed 259 false), (183, .fixed 261 false),
  (183, .fixed 262 false), (256, .fixed 515 false), (256, .fixed 517 false), (256, .fixed 518 false), (258, .fixed 1027 false),
  (258, .fixed 1029 false), (258, .fixed 1030 false), (94, .fixed 49 false), (94, .fixed 50 false), (94, .fixed 52 false),
  (169, .fixed 81 false), (169, .fixed 82 false), (169, .fixed 84 false), (169, .fixed 97 false), (169, .fixed 98 false),
  (169, .fixed 100 false), (163, .fixed 769 false), (163, .fixed 770 false), (163, .fixed 772 false), (166, .fixed 1281 false),
  (166, .fixed 1282 false), (166, .fixed 1284 false), (238, .fixed 1537 false), (238, .fixed 1538 false), (238, .fixed 1540 false),
  (17692, .fixed 304 true)]

def fiveTree36Node11 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix11 :=
  .leaf fiveTree36Combo11 (lpPass_from_binaryGeneric fiveTree36Shape (shapeKnown 11 fiveTree36Shape) fiveTree36Fix11
    fiveTree36Combo11 fiveTree36Slots fiveTree36Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree36Node11

end UnionClosedBoundary.FiniteMask
