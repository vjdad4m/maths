import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo17 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (18, .score 5),
  (20, .score 6), (13, .score 8), (8, .score 9), (9, .score 10), (3, .union 99 43),
  (14, .union 101 15), (3, .union 102 15), (11, .union 102 99), (14, .union 105 15), (130, .union 112 15),
  (56, .union 113 15), (14, .union 113 106), (14, .union 113 108), (103, .union 352 43), (103, .union 352 45),
  (103, .union 352 46), (57, .union 352 47), (103, .union 352 71), (31, .union 352 79), (172, .union 352 118),
  (6, .union 352 121), (6, .union 352 124), (171, .union 352 263), (171, .union 352 267), (171, .union 352 269),
  (171, .union 352 270), (111, .union 352 271), (80, .union 352 291), (80, .union 352 293), (80, .union 352 294),
  (80, .union 352 297), (80, .union 352 298), (80, .union 352 300), (58, .union 352 323), (58, .union 352 325),
  (58, .union 352 326), (58, .union 352 329), (58, .union 352 330), (58, .union 352 332), (218, .union 519 352),
  (218, .union 523 352), (218, .union 525 352), (218, .union 526 352), (168, .union 527 352), (127, .union 547 352),
  (127, .union 549 352), (127, .union 550 352), (57, .union 551 352), (127, .union 553 352), (127, .union 554 352),
  (57, .union 555 352), (57, .union 558 352), (9, .union 579 46), (18, .union 581 78), (39, .union 581 120),
  (55, .union 582 75), (31, .union 583 352), (23, .union 585 45), (2, .union 585 71), (20, .union 586 43),
  (85, .union 586 114), (31, .union 590 352), (81, .union 624 78), (6, .union 628 78), (32, .union 773 77),
  (85, .union 773 116), (46, .union 773 120), (4, .union 774 117), (17, .union 775 579), (80, .union 775 585),
  (14, .union 775 609), (147, .union 777 352), (9, .union 777 581), (14, .union 777 610), (73, .union 778 77),
  (111, .union 782 352), (80, .union 801 352), (80, .union 802 352), (80, .union 804 352), (80, .union 808 352),
  (38, .union 1031 75), (58, .union 1035 836), (8, .union 1037 771), (51, .union 1038 781), (58, .union 1038 834),
  (49, .union 1059 774), (98, .union 1061 779), (39, .union 1062 778), (39, .union 1066 774), (42, .union 1066 780),
  (31, .union 1066 1037), (32, .union 1068 1035), (46, .union 1093 781), (4, .union 1093 1035), (38, .union 1094 780),
  (53, .union 1094 1037), (91, .union 1098 780), (14, .union 1102 352), (25, .union 1120 840), (46, .union 1136 579),
  (11, .union 1136 608), (14, .union 1136 1101), (157, .union 1283 352), (15, .union 1285 46), (2, .union 1285 112),
  (6, .union 1285 115), (2, .union 1285 117), (6, .union 1285 122), (38, .union 1285 368), (40, .union 1285 1067),
  (78, .union 1286 774), (79, .union 1286 1038), (29, .union 1287 556), (12, .union 1287 1097), (98, .union 1289 1037),
  (98, .union 1290 556), (59, .union 1290 778), (30, .union 1291 581), (64, .union 1291 588), (157, .union 1292 352),
  (192, .union 1293 352), (173, .union 1294 352), (50, .union 1313 582), (4, .union 1313 624), (6, .union 1313 626),
  (6, .union 1313 632), (66, .union 1316 1035), (66, .union 1320 1039), (44, .union 1345 1039), (44, .union 1348 1035),
  (162, .union 1539 771), (23, .union 1539 1062), (18, .union 1539 1352), (8, .union 1541 773), (165, .union 1541 1031),
  (30, .union 1541 1120), (40, .union 1542 1063), (44, .union 1542 1346), (317, .union 1543 352), (79, .union 1545 1097),
  (59, .union 1545 1289), (66, .union 1545 1314), (33, .union 1546 840), (64, .union 1546 1059), (14, .union 1546 1061),
  (53, .union 1546 1287), (41, .union 1547 1093), (91, .union 1547 1100), (12, .union 1547 1120), (64, .union 1548 1065),
  (49, .union 1548 1068), (91, .union 1548 1091), (127, .union 1549 39), (12, .union 1549 75), (13, .union 1549 779),
  (58, .union 1550 833), (32, .union 1550 1062), (31, .union 1550 1068), (26, .union 1550 1352), (14, .union 1569 781),
  (16, .union 1569 1038), (42, .union 1569 1039), (41, .union 1569 1065), (41, .union 1570 588), (66, .union 1570 608),
  (6, .union 1570 625), (40, .union 1571 352), (113, .union 1572 352), (40, .union 1573 352), (40, .union 1574 352),
  (113, .union 1576 352), (81, .union 1577 352), (40, .union 1578 352), (89, .union 1580 352), (91, .union 1601 352),
  (91, .union 1602 352), (14, .union 1603 1546), (25, .union 1604 352), (14, .union 1604 616), (48, .union 1604 1285),
  (4, .union 1604 1550), (14, .union 1605 352), (14, .union 1606 352), (91, .union 1608 1542), (93, .union 1609 352),
  (14, .union 1610 352), (14, .union 1612 352), (155, .union 1792 352), (33, .union 1792 579), (157, .union 1793 352),
  (157, .union 1794 352), (256, .union 1795 352), (157, .union 1796 352), (102, .union 1797 352), (172, .union 1798 352),
  (157, .union 1800 352), (153, .union 1801 352), (152, .union 1802 352), (18, .union 1804 1062), (8, .union 1804 1065),
  (40, .union 1804 1070), (14, .union 1804 1095), (14, .union 1804 1099), (40, .union 1824 1069), (25, .union 1824 1546),
  (31, .union 1856 587), (13, .union 1856 1037), (131, .union 1920 352), (57, .union 1920 557), (31, .union 1920 589),
  (8, .union 1920 1547), (180, .union 1921 352), (180, .union 1922 352), (102, .union 1923 352), (180, .union 1924 352),
  (102, .union 1925 352), (102, .union 1926 352), (180, .union 1928 352), (102, .union 1929 352), (102, .union 1930 352),
  (102, .union 1932 352), (41, .union 1952 352), (28, .union 1952 1542), (20, .union 1984 352), (9, .union 1984 581),
  (14, .union 1984 612), (1100, .known 2047), (835, .known 2046), (835, .known 2045), (835, .known 2043),
  (835, .known 2039), (1000, .known 2031), (1000, .known 1919), (128, .fixed 289 false), (128, .fixed 290 false),
  (128, .fixed 292 false), (128, .fixed 296 false), (111, .fixed 321 false), (111, .fixed 322 false), (111, .fixed 324 false),
  (111, .fixed 328 false), (165, .fixed 545 false), (165, .fixed 546 false), (165, .fixed 548 false), (165, .fixed 552 false),
  (148, .fixed 577 false), (148, .fixed 578 false), (148, .fixed 580 false), (148, .fixed 584 false), (154, .fixed 1057 false),
  (154, .fixed 1058 false), (154, .fixed 1060 false), (154, .fixed 1064 false), (137, .fixed 1089 false), (137, .fixed 1090 false),
  (137, .fixed 1092 false), (137, .fixed 1096 false), (199, .fixed 259 false), (199, .fixed 261 false), (199, .fixed 262 false),
  (199, .fixed 265 false), (199, .fixed 266 false), (199, .fixed 268 false), (235, .fixed 515 false), (235, .fixed 517 false),
  (235, .fixed 518 false), (235, .fixed 521 false), (235, .fixed 522 false), (235, .fixed 524 false), (224, .fixed 1027 false),
  (224, .fixed 1029 false), (224, .fixed 1030 false), (224, .fixed 1033 false), (224, .fixed 1034 false), (224, .fixed 1036 false),
  (165, .fixed 35 false), (165, .fixed 37 false), (165, .fixed 38 false), (165, .fixed 41 false), (165, .fixed 42 false),
  (165, .fixed 44 false), (148, .fixed 67 false), (148, .fixed 69 false), (148, .fixed 70 false), (148, .fixed 73 false),
  (148, .fixed 74 false), (148, .fixed 76 false), (199, .fixed 769 false), (199, .fixed 770 false), (199, .fixed 772 false),
  (199, .fixed 776 false), (188, .fixed 1281 false), (188, .fixed 1282 false), (188, .fixed 1284 false), (188, .fixed 1288 false),
  (224, .fixed 1537 false), (224, .fixed 1538 false), (224, .fixed 1540 false), (224, .fixed 1544 false), (128, .fixed 800 false),
  (111, .fixed 832 false), (117, .fixed 1312 false), (100, .fixed 1344 false), (154, .fixed 1568 false), (137, .fixed 1600 false),
  (235, .fixed 7 false), (235, .fixed 11 false), (235, .fixed 13 false), (235, .fixed 14 false), (77, .fixed 97 false),
  (77, .fixed 98 false), (77, .fixed 100 false), (77, .fixed 104 false), (9808, .fixed 352 true)]

def sixTree18Node17 : ShapeUnsat 11 sixTree18Shape sixTree18Fix17 :=
  .leaf sixTree18Combo17 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix17
    sixTree18Combo17 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node17

end UnionClosedBoundary.FiniteMask
