import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree36Combo8 : ShapeLPCombo 11 := [
  (13, .score 0), (7, .score 1), (7, .score 2), (15, .score 4), (16, .score 5),
  (9, .score 6), (15, .score 8), (10, .score 9), (8, .score 10), (38, .union 54 39),
  (33, .union 278 23), (14, .union 278 118), (38, .union 294 39), (41, .union 294 71), (17, .union 305 23),
  (38, .union 305 51), (38, .union 305 53), (61, .union 305 54), (112, .union 305 71), (103, .union 305 83),
  (103, .union 305 85), (122, .union 305 86), (99, .union 305 99), (99, .union 305 101), (160, .union 305 102),
  (37, .union 305 103), (19, .union 305 113), (80, .union 305 114), (80, .union 305 116), (139, .union 305 120),
  (12, .union 305 121), (87, .union 305 122), (87, .union 305 124), (121, .union 305 263), (41, .union 305 275),
  (41, .union 305 277), (55, .union 305 278), (38, .union 305 291), (38, .union 305 293), (19, .union 306 305),
  (19, .union 308 305), (21, .union 327 87), (23, .union 519 337), (84, .union 519 338), (17, .union 519 354),
  (66, .union 531 340), (19, .union 531 353), (33, .union 534 325), (55, .union 534 326), (63, .union 534 354),
  (14, .union 535 327), (14, .union 551 358), (68, .union 579 564), (7, .union 582 561), (89, .union 594 582),
  (5, .union 595 305), (27, .union 596 562), (19, .union 597 342), (168, .union 598 305), (95, .union 610 581),
  (75, .union 614 305), (35, .union 773 610), (57, .union 774 593), (27, .union 775 305), (4, .union 790 305),
  (7, .union 801 582), (14, .union 802 581), (45, .union 804 594), (22, .union 833 562), (9, .union 834 612),
  (15, .union 836 593), (5, .union 837 788), (79, .union 838 547), (48, .union 848 519), (6, .union 848 531),
  (49, .union 864 836), (26, .union 868 305), (62, .union 1031 325), (6, .union 1031 340), (19, .union 1031 562),
  (49, .union 1031 632), (53, .union 1031 836), (7, .union 1043 325), (102, .union 1043 583), (17, .union 1045 23),
  (93, .union 1045 326), (11, .union 1046 340), (80, .union 1046 356), (8, .union 1046 547), (11, .union 1046 579),
  (43, .union 1046 581), (18, .union 1046 582), (67, .union 1047 305), (91, .union 1059 533), (15, .union 1059 836),
  (39, .union 1061 834), (73, .union 1062 579), (26, .union 1073 550), (87, .union 1074 582), (48, .union 1076 834),
  (23, .union 1078 305), (65, .union 1091 549), (67, .union 1091 1061), (39, .union 1091 1076), (28, .union 1093 550),
  (106, .union 1093 596), (37, .union 1093 834), (68, .union 1094 609), (49, .union 1094 624), (72, .union 1094 786),
  (23, .union 1094 804), (5, .union 1094 835), (5, .union 1105 582), (56, .union 1105 773), (30, .union 1105 1062),
  (120, .union 1106 612), (32, .union 1106 788), (28, .union 1107 305), (91, .union 1108 771), (11, .union 1108 785),
  (50, .union 1108 833), (28, .union 1109 305), (102, .union 1110 305), (87, .union 1121 305), (148, .union 1122 305),
  (23, .union 1123 305), (148, .union 1124 305), (23, .union 1125 305), (98, .union 1126 305), (68, .union 1136 305),
  (73, .union 1144 305), (110, .union 1283 305), (110, .union 1285 305), (171, .union 1286 305), (30, .union 1297 305),
  (91, .union 1298 305), (75, .union 1300 305), (16, .union 1300 323), (27, .union 1302 305), (26, .union 1313 305),
  (16, .union 1314 71), (71, .union 1314 305), (87, .union 1316 305), (23, .union 1318 305), (7, .union 1328 327),
  (41, .union 1345 86), (20, .union 1345 294), (30, .union 1345 305), (152, .union 1346 305), (28, .union 1347 305),
  (152, .union 1348 305), (28, .union 1349 305), (102, .union 1350 305), (72, .union 1360 305), (40, .union 1376 305),
  (28, .union 1376 323), (159, .union 1539 305), (159, .union 1541 305), (220, .union 1542 305), (111, .union 1543 305),
  (79, .union 1553 305), (95, .union 1554 305), (45, .union 1554 323), (13, .union 1555 323), (140, .union 1556 305),
  (13, .union 1557 71), (88, .union 1558 305), (76, .union 1569 305), (137, .union 1570 305), (137, .union 1572 305),
  (83, .union 1574 305), (57, .union 1584 305), (141, .union 1601 305), (202, .union 1602 305), (88, .union 1603 305),
  (202, .union 1604 305), (88, .union 1605 305), (53, .union 1606 802), (50, .union 1606 1287), (5, .union 1606 1362),
  (122, .union 1616 305), (21, .union 1618 774), (35, .union 1618 788), (9, .union 1618 1571), (22, .union 1620 549),
  (10, .union 1620 1062), (118, .union 1632 305), (60, .union 1634 774), (5, .union 1636 1364), (23, .union 1636 1606),
  (32, .union 1636 1620), (21, .union 1793 87), (44, .union 1793 305), (15, .union 1793 1094), (42, .union 1794 39),
  (80, .union 1794 305), (9, .union 1794 551), (9, .union 1794 1063), (13, .union 1795 774), (35, .union 1796 305),
  (37, .union 1796 1063), (69, .union 1796 1095), (13, .union 1797 550), (8, .union 1798 550), (54, .union 1798 1062),
  (9, .union 1798 1573), (18, .union 1798 1606), (60, .union 1808 305), (57, .union 1824 1095), (122, .union 1856 305),
  (65, .union 1858 305), (65, .union 1860 305), (200, .union 1920 305), (86, .union 1921 305), (160, .union 1922 305),
  (7, .union 1923 305), (160, .union 1924 305), (7, .union 1925 305), (95, .union 1926 305), (28, .union 1936 305),
  (14, .union 1936 535), (20, .union 1936 550), (58, .union 1952 305), (138, .union 1984 305), (15, .union 1986 326),
  (52, .union 1986 550), (55, .union 1988 23), (13, .union 1988 1606), (1100, .known 2047), (719, .known 2046),
  (861, .known 2045), (861, .known 2043), (1000, .known 2039), (1000, .known 1919), (90, .fixed 273 false),
  (137, .fixed 274 false), (137, .fixed 276 false), (87, .fixed 289 false), (134, .fixed 290 false), (134, .fixed 292 false),
  (137, .fixed 321 false), (185, .fixed 322 false), (185, .fixed 324 false), (128, .fixed 529 false), (175, .fixed 530 false),
  (175, .fixed 532 false), (125, .fixed 545 false), (172, .fixed 546 false), (172, .fixed 548 false), (176, .fixed 577 false),
  (223, .fixed 578 false), (223, .fixed 580 false), (143, .fixed 1041 false), (190, .fixed 1042 false), (190, .fixed 1044 false),
  (140, .fixed 1057 false), (187, .fixed 1058 false), (187, .fixed 1060 false), (191, .fixed 1089 false), (238, .fixed 1090 false),
  (238, .fixed 1092 false), (152, .fixed 19 false), (152, .fixed 21 false), (199, .fixed 22 false), (149, .fixed 35 false),
  (149, .fixed 37 false), (196, .fixed 38 false), (200, .fixed 67 false), (200, .fixed 69 false), (247, .fixed 70 false),
  (152, .fixed 259 false), (152, .fixed 261 false), (199, .fixed 262 false), (190, .fixed 515 false), (190, .fixed 517 false),
  (238, .fixed 518 false), (205, .fixed 1027 false), (205, .fixed 1029 false), (252, .fixed 1030 false), (87, .fixed 49 false),
  (134, .fixed 50 false), (134, .fixed 52 false), (137, .fixed 81 false), (185, .fixed 82 false), (185, .fixed 84 false),
  (134, .fixed 97 false), (182, .fixed 98 false), (182, .fixed 100 false), (128, .fixed 769 false), (175, .fixed 770 false),
  (175, .fixed 772 false), (143, .fixed 1281 false), (190, .fixed 1282 false), (190, .fixed 1284 false), (181, .fixed 1537 false),
  (229, .fixed 1538 false), (229, .fixed 1540 false), (72, .fixed 304 false), (122, .fixed 336 false), (120, .fixed 352 false),
  (110, .fixed 560 false), (161, .fixed 592 false), (158, .fixed 608 false), (113, .fixed 784 false), (110, .fixed 800 false),
  (161, .fixed 832 false), (125, .fixed 1072 false), (176, .fixed 1104 false), (173, .fixed 1120 false), (128, .fixed 1296 false),
  (125, .fixed 1312 false), (176, .fixed 1344 false), (166, .fixed 1552 false), (164, .fixed 1568 false), (214, .fixed 1600 false),
  (120, .fixed 112 false), (166, .fixed 1792 false), (214, .fixed 7 false), (8467, .fixed 305 true)]

def fiveTree36Node8 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix8 :=
  .leaf fiveTree36Combo8 (lpPass_from_binaryGeneric fiveTree36Shape (shapeKnown 11 fiveTree36Shape) fiveTree36Fix8
    fiveTree36Combo8 fiveTree36Slots fiveTree36Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree36Node8

end UnionClosedBoundary.FiniteMask
