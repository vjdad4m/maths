import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Combo16 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (19, .score 5),
  (19, .score 6), (10, .score 8), (10, .score 9), (9, .score 10), (12, .union 78 39),
  (4, .union 101 78), (4, .union 108 43), (202, .union 112 15), (19, .union 112 39), (19, .union 112 43),
  (103, .union 112 45), (104, .union 112 46), (24, .union 112 47), (104, .union 112 71), (104, .union 112 75),
  (21, .union 112 77), (19, .union 112 78), (24, .union 112 79), (23, .union 113 78), (190, .union 263 112),
  (190, .union 267 112), (189, .union 269 112), (190, .union 270 112), (130, .union 271 112), (50, .union 293 112),
  (48, .union 294 112), (91, .union 297 112), (92, .union 298 112), (91, .union 300 112), (9, .union 301 112),
  (92, .union 323 112), (91, .union 325 112), (92, .union 326 112), (10, .union 327 112), (50, .union 329 112),
  (48, .union 330 112), (20, .union 330 291), (10, .union 331 112), (50, .union 332 112), (9, .union 333 112),
  (10, .union 334 112), (190, .union 519 112), (190, .union 523 112), (189, .union 525 112), (190, .union 526 112),
  (130, .union 527 112), (48, .union 547 112), (50, .union 549 112), (92, .union 550 112), (10, .union 551 112),
  (50, .union 553 112), (48, .union 554 112), (10, .union 555 112), (91, .union 556 112), (10, .union 558 112),
  (92, .union 579 112), (91, .union 581 112), (44, .union 582 43), (48, .union 582 112), (10, .union 583 112),
  (91, .union 585 112), (92, .union 586 112), (50, .union 588 112), (10, .union 590 112), (178, .union 771 112),
  (177, .union 773 112), (178, .union 774 112), (115, .union 775 112), (177, .union 777 112), (178, .union 778 112),
  (115, .union 779 112), (177, .union 780 112), (114, .union 781 112), (115, .union 782 112), (158, .union 801 112),
  (80, .union 802 112), (79, .union 804 112), (79, .union 808 112), (79, .union 836 112), (79, .union 840 112),
  (194, .union 1031 112), (194, .union 1035 112), (193, .union 1037 112), (194, .union 1038 112), (135, .union 1039 112),
  (134, .union 1059 112), (40, .union 1061 112), (96, .union 1062 112), (15, .union 1063 112), (95, .union 1065 112),
  (57, .union 1066 833), (95, .union 1068 112), (14, .union 1069 112), (55, .union 1091 1061), (95, .union 1093 112),
  (38, .union 1094 112), (15, .union 1095 112), (40, .union 1097 112), (96, .union 1098 112), (15, .union 1099 112),
  (9, .union 1100 1091), (15, .union 1102 112), (38, .union 1136 1066), (20, .union 1136 1100), (14, .union 1136 1101),
  (182, .union 1283 112), (181, .union 1285 112), (182, .union 1286 112), (120, .union 1287 112), (181, .union 1289 112),
  (182, .union 1290 112), (120, .union 1291 112), (181, .union 1292 112), (119, .union 1293 112), (120, .union 1294 112),
  (82, .union 1313 112), (1, .union 1313 293), (84, .union 1314 112), (83, .union 1316 112), (83, .union 1320 112),
  (70, .union 1345 112), (28, .union 1346 1100), (69, .union 1348 112), (69, .union 1352 112), (14, .union 1352 114),
  (182, .union 1539 112), (181, .union 1541 112), (182, .union 1542 112), (120, .union 1543 112), (181, .union 1545 112),
  (182, .union 1546 112), (120, .union 1547 112), (181, .union 1548 112), (119, .union 1549 112), (120, .union 1550 112),
  (83, .union 1569 112), (67, .union 1570 112), (2, .union 1570 1091), (83, .union 1572 112), (83, .union 1576 112),
  (69, .union 1601 112), (84, .union 1602 112), (5, .union 1604 99), (5, .union 1604 102), (69, .union 1608 112),
  (41, .union 1792 332), (27, .union 1792 624), (15, .union 1792 834), (29, .union 1792 1091), (31, .union 1792 1094),
  (15, .union 1792 1570), (14, .union 1792 1601), (16, .union 1792 1604), (14, .union 1792 1608), (36, .union 1793 43),
  (45, .union 1793 78), (5, .union 1793 106), (26, .union 1793 368), (57, .union 1793 1604), (82, .union 1794 77),
  (72, .union 1794 291), (17, .union 1794 330), (44, .union 1795 547), (7, .union 1795 549), (41, .union 1795 553),
  (14, .union 1795 1348), (79, .union 1796 120), (44, .union 1796 294), (32, .union 1796 368), (15, .union 1796 1067),
  (7, .union 1798 330), (41, .union 1798 588), (39, .union 1798 1100), (79, .union 1800 116), (34, .union 1800 549),
  (22, .union 1800 833), (35, .union 1800 1346), (42, .union 1801 39), (44, .union 1801 554), (19, .union 1801 1798),
  (1, .union 1802 1091), (105, .union 1802 1797), (105, .union 1804 112), (71, .union 1824 112), (71, .union 1856 112),
  (127, .union 1920 112), (32, .union 1920 113), (66, .union 1920 114), (10, .union 1920 295), (9, .union 1920 557),
  (196, .union 1921 112), (197, .union 1922 112), (40, .union 1923 624), (55, .union 1923 1097), (21, .union 1923 1346),
  (196, .union 1924 112), (40, .union 1925 293), (9, .union 1925 368), (65, .union 1925 834), (116, .union 1926 112),
  (196, .union 1928 112), (115, .union 1929 112), (116, .union 1930 112), (30, .union 1932 39), (4, .union 1932 105),
  (41, .union 1932 329), (26, .union 1932 1094), (13, .union 1932 1345), (24, .union 1952 113), (10, .union 1952 299),
  (10, .union 1952 302), (10, .union 1952 587), (9, .union 1952 589), (15, .union 1952 1070), (76, .union 1984 112),
  (1100, .known 2047), (826, .known 2046), (828, .known 2045), (826, .known 2043), (826, .known 2039),
  (1000, .known 2031), (1000, .known 1919), (140, .fixed 289 false), (141, .fixed 290 false), (140, .fixed 292 false),
  (140, .fixed 296 false), (140, .fixed 321 false), (141, .fixed 322 false), (140, .fixed 324 false), (140, .fixed 328 false),
  (140, .fixed 545 false), (141, .fixed 546 false), (140, .fixed 548 false), (140, .fixed 552 false), (140, .fixed 577 false),
  (141, .fixed 578 false), (140, .fixed 580 false), (140, .fixed 584 false), (143, .fixed 1057 false), (144, .fixed 1058 false),
  (143, .fixed 1060 false), (143, .fixed 1064 false), (143, .fixed 1089 false), (144, .fixed 1090 false), (143, .fixed 1092 false),
  (143, .fixed 1096 false), (217, .fixed 259 false), (216, .fixed 261 false), (217, .fixed 262 false), (216, .fixed 265 false),
  (217, .fixed 266 false), (216, .fixed 268 false), (217, .fixed 515 false), (216, .fixed 517 false), (217, .fixed 518 false),
  (216, .fixed 521 false), (217, .fixed 522 false), (216, .fixed 524 false), (220, .fixed 1027 false), (220, .fixed 1029 false),
  (220, .fixed 1030 false), (220, .fixed 1033 false), (220, .fixed 1034 false), (220, .fixed 1036 false), (150, .fixed 35 false),
  (149, .fixed 37 false), (150, .fixed 38 false), (149, .fixed 41 false), (150, .fixed 42 false), (149, .fixed 44 false),
  (150, .fixed 67 false), (149, .fixed 69 false), (150, .fixed 70 false), (149, .fixed 73 false), (150, .fixed 74 false),
  (149, .fixed 76 false), (207, .fixed 769 false), (208, .fixed 770 false), (207, .fixed 772 false), (207, .fixed 776 false),
  (210, .fixed 1281 false), (211, .fixed 1282 false), (210, .fixed 1284 false), (210, .fixed 1288 false), (210, .fixed 1537 false),
  (211, .fixed 1538 false), (210, .fixed 1540 false), (210, .fixed 1544 false), (131, .fixed 800 false), (131, .fixed 832 false),
  (134, .fixed 1312 false), (134, .fixed 1344 false), (134, .fixed 1568 false), (134, .fixed 1600 false), (226, .fixed 7 false),
  (226, .fixed 11 false), (226, .fixed 13 false), (226, .fixed 14 false), (73, .fixed 97 false), (73, .fixed 98 false),
  (73, .fixed 100 false), (73, .fixed 104 false), (63, .fixed 352 false), (63, .fixed 608 false), (67, .fixed 1120 false),
  (13710, .fixed 112 true)]

def sixTree18Node16 : ShapeUnsat 11 sixTree18Shape sixTree18Fix16 :=
  .leaf sixTree18Combo16 (lpPass_from_elevenFast sixTree18Shape (shapeKnown 11 sixTree18Shape) sixTree18Fix16
    sixTree18Combo16 sixTree18Slots sixTree18Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree18Node16

end UnionClosedBoundary.FiniteMask
