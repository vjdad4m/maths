import CardinalityElevenFiveTree14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree14Combo6 : ShapeLPCombo 11 := [
  (16, .score 0), (16, .score 1), (7, .score 2), (8, .score 3), (15, .score 5),
  (21, .score 8), (9, .score 9), (8, .score 10), (60, .union 37 11), (13, .union 45 15),
  (77, .union 50 13), (18, .union 57 14), (110, .union 259 13), (75, .union 259 35), (74, .union 259 37),
  (134, .union 259 38), (17, .union 259 39), (108, .union 259 41), (107, .union 259 42), (14, .union 259 43),
  (192, .union 259 44), (78, .union 259 45), (91, .union 259 46), (49, .union 259 49), (105, .union 259 50),
  (244, .union 259 52), (21, .union 259 53), (10, .union 259 55), (242, .union 259 56), (36, .union 259 58),
  (2, .union 259 59), (232, .union 259 60), (100, .union 259 61), (100, .union 259 62), (52, .union 261 53),
  (52, .union 262 54), (41, .union 266 54), (20, .union 268 54), (33, .union 268 259), (35, .union 289 259),
  (12, .union 300 259), (108, .union 308 14), (6, .union 316 259), (9, .union 316 265), (8, .union 515 14),
  (25, .union 515 42), (11, .union 515 49), (9, .union 517 259), (59, .union 517 268), (73, .union 517 292),
  (116, .union 518 49), (25, .union 518 259), (36, .union 518 268), (8, .union 519 307), (163, .union 521 259),
  (13, .union 522 41), (9, .union 522 54), (120, .union 522 57), (68, .union 523 304), (151, .union 524 259),
  (34, .union 524 270), (25, .union 524 312), (144, .union 525 259), (92, .union 545 259), (19, .union 545 261),
  (49, .union 546 7), (72, .union 546 259), (181, .union 548 259), (77, .union 549 259), (77, .union 550 259),
  (179, .union 552 259), (74, .union 553 259), (74, .union 554 259), (151, .union 556 259), (158, .union 560 259),
  (141, .union 561 259), (13, .union 562 262), (218, .union 564 259), (83, .union 565 259), (83, .union 566 259),
  (215, .union 568 259), (79, .union 569 259), (79, .union 570 259), (173, .union 572 259), (73, .union 769 560),
  (4, .union 770 57), (4, .union 770 304), (69, .union 770 562), (126, .union 772 259), (10, .union 772 521),
  (20, .union 774 58), (17, .union 777 58), (82, .union 800 259), (26, .union 804 259), (2, .union 1027 50),
  (83, .union 1027 58), (36, .union 1027 526), (11, .union 1029 305), (134, .union 1029 776), (4, .union 1030 59),
  (35, .union 1030 290), (25, .union 1030 296), (28, .union 1030 300), (17, .union 1030 778), (77, .union 1031 312),
  (36, .union 1033 54), (68, .union 1033 296), (31, .union 1034 306), (87, .union 1034 780), (11, .union 1035 41),
  (15, .union 1035 517), (165, .union 1036 259), (73, .union 1036 304), (20, .union 1037 773), (91, .union 1037 816),
  (48, .union 1038 51), (14, .union 1038 57), (89, .union 1038 259), (126, .union 1057 259), (32, .union 1058 7),
  (19, .union 1058 259), (75, .union 1058 1033), (6, .union 1059 259), (186, .union 1060 259), (83, .union 1061 259),
  (83, .union 1062 259), (183, .union 1064 259), (80, .union 1065 259), (80, .union 1066 259), (157, .union 1068 259),
  (236, .union 1072 259), (54, .union 1073 14), (39, .union 1073 515), (20, .union 1073 517), (7, .union 1073 522),
  (28, .union 1073 1035), (55, .union 1074 259), (33, .union 1074 515), (25, .union 1074 522), (36, .union 1074 1034),
  (225, .union 1076 259), (90, .union 1077 259), (90, .union 1078 259), (222, .union 1080 259), (87, .union 1081 259),
  (123, .union 1082 259), (181, .union 1084 259), (3, .union 1281 312), (35, .union 1281 526), (23, .union 1282 524),
  (126, .union 1284 259), (26, .union 1285 269), (26, .union 1286 259), (109, .union 1288 259), (15, .union 1288 1029),
  (15, .union 1288 1030), (23, .union 1289 259), (23, .union 1290 259), (33, .union 1292 259), (2, .union 1292 262),
  (21, .union 1292 1029), (44, .union 1292 1282), (87, .union 1312 259), (32, .union 1316 259), (29, .union 1320 259),
  (72, .union 1328 15), (28, .union 1332 259), (25, .union 1336 259), (17, .union 1537 7), (5, .union 1537 259),
  (79, .union 1537 265), (7, .union 1537 780), (19, .union 1537 1035), (16, .union 1537 1284), (25, .union 1537 1328),
  (168, .union 1538 259), (60, .union 1539 562), (227, .union 1540 259), (67, .union 1541 11), (8, .union 1541 269),
  (22, .union 1541 292), (40, .union 1541 1281), (79, .union 1542 259), (23, .union 1542 262), (23, .union 1542 316),
  (3, .union 1542 1034), (9, .union 1542 1037), (177, .union 1544 259), (38, .union 1544 266), (10, .union 1544 545),
  (134, .union 1545 259), (33, .union 1546 51), (85, .union 1546 53), (1, .union 1546 515), (14, .union 1546 1282),
  (210, .union 1548 259), (73, .union 1549 259), (77, .union 1550 259), (173, .union 1568 259), (143, .union 1572 259),
  (140, .union 1576 259), (208, .union 1584 259), (163, .union 1588 259), (160, .union 1592 259), (19, .union 1792 261),
  (56, .union 1792 1030), (21, .union 1792 1034), (31, .union 1792 1037), (9, .union 1793 49), (9, .union 1794 266),
  (9, .union 1796 305), (73, .union 1796 526), (4, .union 1796 769), (16, .union 1800 7), (63, .union 1800 519),
  (4, .union 1800 1281), (11, .union 1804 305), (15, .union 1824 7), (173, .union 1984 259), (102, .union 1988 259),
  (98, .union 1992 259), (1100, .known 2047), (670, .known 2046), (670, .known 2045), (849, .known 2043),
  (842, .known 2039), (1000, .known 2031), (10746, .fixed 259 true)]

def fiveTree14Node6 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix6 :=
  .leaf fiveTree14Combo6 (lpPass_from_binaryGeneric fiveTree14Shape (shapeKnown 11 fiveTree14Shape) fiveTree14Fix6
    fiveTree14Combo6 fiveTree14Slots fiveTree14Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree14Node6

end UnionClosedBoundary.FiniteMask
