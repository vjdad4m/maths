import CardinalityElevenFiveTree19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree19Combo3 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (9, .score 2), (9, .score 3), (22, .score 5),
  (11, .score 6), (12, .score 9), (12, .score 10), (126, .union 35 14), (137, .union 73 35),
  (21, .union 74 35), (97, .union 74 38), (65, .union 75 35), (190, .union 76 35), (125, .union 77 35),
  (8, .union 79 35), (3, .union 97 35), (85, .union 97 44), (7, .union 98 14), (8, .union 98 35),
  (104, .union 100 35), (15, .union 101 35), (9, .union 102 35), (9, .union 104 13), (160, .union 112 11),
  (10, .union 112 13), (95, .union 113 7), (50, .union 114 14), (8, .union 114 15), (12, .union 515 78),
  (21, .union 515 116), (7, .union 515 117), (63, .union 515 120), (139, .union 517 35), (29, .union 517 98),
  (97, .union 518 42), (36, .union 518 114), (30, .union 518 124), (23, .union 519 70), (33, .union 519 78),
  (34, .union 519 108), (131, .union 521 35), (23, .union 521 67), (9, .union 521 106), (4, .union 521 113),
  (8, .union 522 35), (114, .union 522 69), (7, .union 522 121), (15, .union 523 105), (183, .union 524 35),
  (2, .union 525 35), (111, .union 526 35), (6, .union 549 75), (6, .union 553 73), (75, .union 579 35),
  (100, .union 581 35), (94, .union 582 35), (100, .union 585 35), (94, .union 586 35), (120, .union 588 35),
  (84, .union 608 35), (9, .union 612 35), (9, .union 616 35), (94, .union 624 35), (23, .union 1027 70),
  (99, .union 1027 116), (25, .union 1027 556), (139, .union 1029 35), (29, .union 1029 523), (2, .union 1030 44),
  (25, .union 1030 46), (12, .union 1030 98), (41, .union 1030 111), (47, .union 1030 523), (56, .union 1031 120),
  (34, .union 1031 522), (139, .union 1033 35), (29, .union 1033 44), (44, .union 1034 71), (23, .union 1034 75),
  (96, .union 1034 107), (62, .union 1035 70), (29, .union 1035 98), (43, .union 1036 35), (95, .union 1036 104),
  (45, .union 1036 515), (116, .union 1037 35), (111, .union 1038 35), (6, .union 1061 75), (6, .union 1065 13),
  (25, .union 1068 35), (75, .union 1091 35), (53, .union 1093 74), (94, .union 1094 35), (100, .union 1097 35),
  (94, .union 1098 35), (120, .union 1100 35), (84, .union 1120 35), (9, .union 1128 1124), (94, .union 1136 35),
  (3, .union 1537 13), (144, .union 1537 35), (8, .union 1538 11), (9, .union 1538 13), (26, .union 1538 35),
  (39, .union 1538 67), (30, .union 1538 70), (32, .union 1538 73), (31, .union 1539 70), (34, .union 1539 1030),
  (163, .union 1540 35), (84, .union 1541 35), (7, .union 1541 78), (85, .union 1542 35), (163, .union 1544 35),
  (91, .union 1545 35), (7, .union 1546 7), (78, .union 1546 35), (111, .union 1548 35), (55, .union 1568 13),
  (22, .union 1568 78), (150, .union 1600 35), (75, .union 1601 35), (69, .union 1602 35), (94, .union 1604 35),
  (94, .union 1608 35), (23, .union 1920 13), (109, .union 1920 15), (56, .union 1920 71), (45, .union 1920 78),
  (47, .union 1920 1093), (203, .union 1921 35), (65, .union 1922 7), (47, .union 1922 35), (6, .union 1922 43),
  (18, .union 1922 47), (61, .union 1922 69), (72, .union 1923 13), (228, .union 1924 35), (109, .union 1925 35),
  (101, .union 1926 35), (228, .union 1928 35), (109, .union 1929 35), (101, .union 1930 35), (138, .union 1932 35),
  (92, .union 1952 67), (208, .union 1984 35), (86, .union 1985 37), (16, .union 1986 37), (6, .union 1986 39),
  (18, .union 1986 41), (83, .union 1988 41), (31, .union 1988 45), (114, .union 1992 525), (1100, .known 2047),
  (756, .known 2046), (743, .known 2045), (803, .known 2043), (803, .known 2039), (1000, .known 2031),
  (81, .fixed 545 false), (77, .fixed 546 false), (97, .fixed 548 false), (97, .fixed 552 false), (155, .fixed 577 false),
  (150, .fixed 578 false), (170, .fixed 580 false), (170, .fixed 584 false), (81, .fixed 1057 false), (77, .fixed 1058 false),
  (97, .fixed 1060 false), (97, .fixed 1064 false), (155, .fixed 1089 false), (150, .fixed 1090 false), (170, .fixed 1092 false),
  (170, .fixed 1096 false), (6211, .fixed 35 true)]

def fiveTree19Node3 : ShapeUnsat 11 fiveTree19Shape fiveTree19Fix3 :=
  .leaf fiveTree19Combo3 (lpPass_from_binaryGeneric fiveTree19Shape (shapeKnown 11 fiveTree19Shape) fiveTree19Fix3
    fiveTree19Combo3 fiveTree19Slots fiveTree19Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree19Node3

end UnionClosedBoundary.FiniteMask
