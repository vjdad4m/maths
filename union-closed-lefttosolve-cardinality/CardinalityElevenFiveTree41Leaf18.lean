import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo18 : ShapeLPCombo 11 := [
  (15, .score 0), (7, .score 1), (15, .score 3), (23, .score 5), (8, .score 6),
  (17, .score 8), (7, .score 9), (7, .score 10), (53, .union 67 42), (73, .union 97 15),
  (54, .union 259 73), (23, .union 259 77), (144, .union 289 11), (127, .union 289 13), (248, .union 289 14),
  (28, .union 289 41), (48, .union 289 44), (55, .union 289 46), (78, .union 289 73), (190, .union 289 74),
  (95, .union 289 75), (237, .union 289 76), (230, .union 289 78), (105, .union 289 79), (73, .union 289 104),
  (19, .union 289 106), (51, .union 289 112), (65, .union 289 113), (154, .union 289 114), (13, .union 289 115),
  (80, .union 289 120), (87, .union 289 124), (70, .union 289 265), (105, .union 289 266), (11, .union 296 289),
  (15, .union 321 267), (101, .union 321 289), (173, .union 322 289), (4, .union 323 289), (116, .union 328 289),
  (74, .union 330 289), (88, .union 332 289), (79, .union 334 289), (25, .union 353 270), (38, .union 515 98),
  (22, .union 515 266), (117, .union 515 289), (141, .union 521 289), (198, .union 522 289), (106, .union 523 289),
  (245, .union 524 289), (59, .union 525 323), (24, .union 525 352), (240, .union 526 289), (119, .union 527 289),
  (64, .union 545 13), (14, .union 545 289), (65, .union 546 289), (10, .union 547 67), (20, .union 547 77),
  (28, .union 552 289), (11, .union 552 515), (8, .union 554 289), (64, .union 556 289), (12, .union 558 67),
  (14, .union 558 289), (182, .union 577 289), (244, .union 578 289), (76, .union 579 269), (38, .union 579 289),
  (19, .union 579 546), (187, .union 584 289), (91, .union 585 289), (165, .union 586 289), (226, .union 588 289),
  (100, .union 589 289), (190, .union 590 289), (116, .union 608 268), (12, .union 608 525), (5, .union 609 268),
  (30, .union 610 289), (59, .union 610 368), (150, .union 624 289), (8, .union 625 289), (98, .union 626 289),
  (61, .union 769 108), (50, .union 769 289), (13, .union 769 369), (39, .union 770 112), (71, .union 770 525),
  (22, .union 771 270), (86, .union 776 289), (39, .union 776 771), (11, .union 777 515), (85, .union 778 289),
  (93, .union 782 289), (27, .union 800 556), (15, .union 803 77), (31, .union 832 46), (54, .union 832 546),
  (65, .union 833 780), (39, .union 834 800), (70, .union 840 289), (74, .union 844 289), (88, .union 1027 112),
  (110, .union 1027 289), (131, .union 1033 289), (198, .union 1034 289), (85, .union 1035 289), (245, .union 1036 289),
  (31, .union 1037 834), (240, .union 1038 289), (108, .union 1039 289), (7, .union 1057 780), (10, .union 1057 1033),
  (65, .union 1057 1037), (21, .union 1058 832), (65, .union 1058 834), (24, .union 1064 771), (30, .union 1066 289),
  (18, .union 1068 289), (26, .union 1070 289), (183, .union 1089 289), (4, .union 1089 545), (244, .union 1090 289),
  (67, .union 1091 35), (98, .union 1091 270), (186, .union 1096 289), (91, .union 1097 289), (165, .union 1098 289),
  (225, .union 1100 289), (100, .union 1101 289), (190, .union 1102 289), (59, .union 1120 770), (149, .union 1136 289),
  (7, .union 1137 289), (97, .union 1138 289), (97, .union 1281 289), (22, .union 1281 554), (5, .union 1281 833),
  (8, .union 1282 44), (9, .union 1282 46), (55, .union 1282 289), (9, .union 1282 802), (71, .union 1282 1037),
  (23, .union 1283 15), (15, .union 1283 113), (46, .union 1283 332), (124, .union 1288 289), (85, .union 1290 289),
  (47, .union 1292 289), (51, .union 1292 1122), (2, .union 1293 803), (92, .union 1294 289), (65, .union 1312 832),
  (32, .union 1313 77), (9, .union 1314 268), (32, .union 1344 42), (93, .union 1344 98), (15, .union 1344 780),
  (9, .union 1344 834), (21, .union 1344 1035), (8, .union 1345 271), (19, .union 1345 780), (74, .union 1346 15),
  (69, .union 1346 289), (70, .union 1352 289), (52, .union 1537 44), (21, .union 1537 45), (53, .union 1537 1058),
  (68, .union 1537 1120), (10, .union 1538 609), (53, .union 1538 1064), (72, .union 1538 1068), (15, .union 1538 1121),
  (11, .union 1538 1289), (43, .union 1538 1345), (45, .union 1539 268), (43, .union 1539 289), (40, .union 1539 780),
  (48, .union 1539 1292), (195, .union 1544 289), (102, .union 1545 289), (176, .union 1546 289), (39, .union 1547 289),
  (236, .union 1548 289), (113, .union 1549 289), (203, .union 1550 289), (37, .union 1551 289), (52, .union 1568 67),
  (84, .union 1568 289), (19, .union 1569 99), (3, .union 1569 781), (4, .union 1569 1064), (100, .union 1570 289),
  (26, .union 1576 289), (21, .union 1580 289), (9, .union 1600 108), (158, .union 1600 289), (43, .union 1600 552),
  (30, .union 1600 1059), (161, .union 1601 289), (234, .union 1602 289), (111, .union 1603 289), (161, .union 1608 289),
  (111, .union 1610 289), (185, .union 1612 289), (122, .union 1614 289), (55, .union 1632 67), (30, .union 1632 1282),
  (18, .union 1634 289), (92, .union 1648 289), (13, .union 1650 770), (66, .union 1792 77), (68, .union 1792 290),
  (33, .union 1792 352), (2, .union 1792 546), (10, .union 1792 1039), (81, .union 1793 289), (154, .union 1794 289),
  (9, .union 1795 67), (4, .union 1795 270), (81, .union 1800 289), (87, .union 1804 289), (5, .union 1824 289),
  (18, .union 1856 35), (24, .union 1856 44), (10, .union 1856 108), (50, .union 1856 259), (38, .union 1856 1122),
  (94, .union 1858 289), (183, .union 1920 289), (32, .union 1920 579), (87, .union 1921 289), (177, .union 1922 289),
  (7, .union 1923 289), (87, .union 1928 289), (94, .union 1932 289), (10, .union 1953 323), (4, .union 1953 577),
  (46, .union 1953 1538), (159, .union 1984 289), (92, .union 1986 289), (1100, .known 2047), (687, .known 2046),
  (858, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1919), (14049, .fixed 289 true)]

def fiveTree41Node18 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix18 :=
  .leaf fiveTree41Combo18 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix18
    fiveTree41Combo18 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node18

end UnionClosedBoundary.FiniteMask
