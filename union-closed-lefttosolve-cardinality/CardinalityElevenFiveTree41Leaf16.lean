import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo16 : ShapeLPCombo 11 := [
  (7, .score 0), (5, .score 1), (27, .score 3), (21, .score 5), (10, .score 6),
  (13, .score 8), (6, .score 9), (11, .score 10), (13, .union 67 41), (31, .union 67 42),
  (145, .union 76 35), (116, .union 97 13), (59, .union 98 14), (31, .union 98 74), (49, .union 99 11),
  (64, .union 99 75), (94, .union 112 73), (16, .union 112 77), (76, .union 113 11), (46, .union 113 13),
  (33, .union 113 14), (124, .union 114 15), (39, .union 114 78), (90, .union 115 78), (64, .union 259 44),
  (2, .union 259 45), (25, .union 259 46), (80, .union 259 74), (16, .union 259 97), (34, .union 259 112),
  (67, .union 296 79), (31, .union 296 267), (74, .union 296 269), (127, .union 296 270), (27, .union 296 271),
  (80, .union 296 291), (184, .union 323 296), (51, .union 328 296), (9, .union 330 296), (51, .union 332 296),
  (89, .union 352 296), (35, .union 353 296), (58, .union 354 296), (100, .union 368 296), (31, .union 369 296),
  (59, .union 370 296), (273, .union 515 296), (129, .union 524 296), (139, .union 525 296), (162, .union 526 296),
  (107, .union 527 296), (60, .union 547 296), (86, .union 547 523), (21, .union 552 296), (13, .union 556 296),
  (250, .union 579 296), (15, .union 584 268), (88, .union 584 296), (52, .union 585 296), (75, .union 586 296),
  (117, .union 588 296), (52, .union 589 296), (80, .union 590 296), (104, .union 608 268), (36, .union 608 296),
  (101, .union 609 296), (124, .union 610 296), (60, .union 611 296), (166, .union 624 296), (112, .union 625 296),
  (140, .union 626 296), (213, .union 769 296), (152, .union 770 296), (31, .union 770 627), (2, .union 771 15),
  (90, .union 771 77), (40, .union 771 112), (42, .union 771 524), (31, .union 771 627), (12, .union 781 771),
  (43, .union 801 67), (9, .union 801 296), (49, .union 802 67), (42, .union 802 296), (20, .union 803 67),
  (36, .union 832 115), (126, .union 832 296), (35, .union 833 800), (9, .union 834 523), (7, .union 834 800),
  (42, .union 864 778), (240, .union 1027 296), (45, .union 1035 880), (48, .union 1036 770), (23, .union 1036 835),
  (97, .union 1037 834), (120, .union 1038 833), (18, .union 1039 832), (37, .union 1059 780), (207, .union 1091 296),
  (29, .union 1100 782), (42, .union 1100 834), (4, .union 1100 864), (39, .union 1120 800), (63, .union 1120 1096),
  (19, .union 1121 777), (2, .union 1121 1035), (47, .union 1122 780), (34, .union 1122 1059), (41, .union 1123 296),
  (124, .union 1136 835), (34, .union 1138 800), (17, .union 1138 833), (37, .union 1138 1039), (180, .union 1281 296),
  (198, .union 1282 296), (154, .union 1283 296), (11, .union 1288 782), (7, .union 1288 1035), (14, .union 1288 1121),
  (50, .union 1312 1036), (32, .union 1312 1059), (25, .union 1313 296), (48, .union 1314 296), (88, .union 1344 14),
  (59, .union 1344 98), (16, .union 1344 1036), (25, .union 1345 15), (22, .union 1345 35), (77, .union 1345 776),
  (6, .union 1345 1120), (152, .union 1346 296), (231, .union 1537 296), (6, .union 1538 1096), (9, .union 1538 1097),
  (32, .union 1538 1098), (23, .union 1538 1121), (60, .union 1538 1137), (20, .union 1538 1283), (11, .union 1538 1288),
  (42, .union 1538 1292), (3, .union 1538 1376), (240, .union 1539 296), (95, .union 1544 1347), (42, .union 1545 1538),
  (65, .union 1546 296), (31, .union 1547 296), (108, .union 1548 296), (41, .union 1549 296), (69, .union 1550 296),
  (4, .union 1568 11), (1, .union 1568 259), (112, .union 1568 296), (15, .union 1568 801), (56, .union 1569 67),
  (35, .union 1569 296), (114, .union 1570 296), (48, .union 1571 296), (214, .union 1600 296), (195, .union 1601 296),
  (218, .union 1602 296), (175, .union 1603 296), (20, .union 1608 296), (14, .union 1612 296), (69, .union 1632 296),
  (21, .union 1634 296), (73, .union 1648 296), (16, .union 1650 832), (148, .union 1792 296), (40, .union 1792 834),
  (15, .union 1793 114), (145, .union 1793 296), (2, .union 1793 523), (186, .union 1794 296), (235, .union 1795 296),
  (36, .union 1824 67), (141, .union 1856 296), (80, .union 1857 296), (149, .union 1858 296), (228, .union 1920 296),
  (188, .union 1921 296), (216, .union 1922 296), (151, .union 1923 296), (33, .union 1952 296), (161, .union 1984 296),
  (86, .union 1985 296), (119, .union 1986 296), (1100, .known 2047), (847, .known 2046), (901, .known 2045),
  (1000, .known 2043), (1000, .known 2031), (1000, .known 1919), (106, .fixed 289 false), (124, .fixed 290 false),
  (187, .fixed 321 false), (205, .fixed 322 false), (157, .fixed 545 false), (175, .fixed 546 false), (238, .fixed 577 false),
  (256, .fixed 578 false), (124, .fixed 1057 false), (142, .fixed 1058 false), (205, .fixed 1089 false), (223, .fixed 1090 false),
  (68, .fixed 265 false), (86, .fixed 266 false), (119, .fixed 521 false), (137, .fixed 522 false), (86, .fixed 1033 false),
  (104, .fixed 1034 false), (9608, .fixed 296 true)]

def fiveTree41Node16 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix16 :=
  .leaf fiveTree41Combo16 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix16
    fiveTree41Combo16 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node16

end UnionClosedBoundary.FiniteMask
