import CardinalityElevenFiveTree19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree19Combo2 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (15, .score 5),
  (14, .score 6), (18, .score 9), (18, .score 10), (4, .union 97 7), (4, .union 97 11),
  (62, .union 98 13), (20, .union 99 13), (30, .union 104 7), (4, .union 104 13), (16, .union 105 14),
  (4, .union 106 100), (14, .union 112 14), (73, .union 113 46), (14, .union 113 102), (54, .union 114 47),
  (28, .union 114 79), (14, .union 114 105), (14, .union 116 45), (49, .union 515 39), (32, .union 515 79),
  (13, .union 515 98), (56, .union 515 124), (24, .union 517 113), (77, .union 517 118), (43, .union 518 71),
  (33, .union 518 78), (64, .union 518 102), (92, .union 519 121), (8, .union 519 122), (69, .union 521 108),
  (9, .union 522 105), (92, .union 523 117), (8, .union 523 118), (9, .union 524 99), (136, .union 524 112),
  (92, .union 525 115), (8, .union 525 118), (15, .union 526 99), (85, .union 526 101), (15, .union 527 97),
  (48, .union 547 77), (48, .union 550 75), (48, .union 553 11), (48, .union 554 71), (48, .union 556 7),
  (52, .union 579 45), (36, .union 581 43), (17, .union 581 45), (52, .union 582 104), (10, .union 585 46),
  (43, .union 585 116), (33, .union 586 43), (20, .union 586 98), (7, .union 608 11), (65, .union 608 14),
  (2, .union 624 71), (42, .union 624 77), (11, .union 624 97), (11, .union 624 98), (49, .union 1027 39),
  (43, .union 1027 71), (5, .union 1027 524), (52, .union 1027 588), (9, .union 1029 100), (141, .union 1029 522),
  (77, .union 1030 521), (100, .union 1031 120), (34, .union 1033 39), (14, .union 1033 43), (2, .union 1033 98),
  (43, .union 1034 75), (90, .union 1034 97), (18, .union 1034 100), (100, .union 1035 116), (43, .union 1036 46),
  (107, .union 1036 100), (49, .union 1037 45), (31, .union 1037 98), (7, .union 1037 116), (13, .union 1037 624),
  (52, .union 1038 120), (48, .union 1038 549), (15, .union 1039 97), (48, .union 1059 77), (48, .union 1061 15),
  (41, .union 1062 13), (7, .union 1062 46), (11, .union 1065 7), (37, .union 1065 517), (35, .union 1066 11),
  (13, .union 1066 517), (48, .union 1068 43), (52, .union 1091 104), (52, .union 1094 122), (7, .union 1097 102),
  (46, .union 1097 106), (52, .union 1098 113), (52, .union 1100 114), (61, .union 1120 7), (11, .union 1120 120),
  (26, .union 1136 11), (52, .union 1136 1093), (60, .union 1537 11), (24, .union 1537 13), (73, .union 1538 14),
  (15, .union 1539 114), (49, .union 1540 13), (35, .union 1540 106), (15, .union 1541 7), (15, .union 1542 7),
  (5, .union 1544 7), (50, .union 1544 112), (15, .union 1545 108), (15, .union 1546 14), (15, .union 1548 13),
  (33, .union 1568 14), (11, .union 1568 1538), (15, .union 1600 7), (2, .union 1600 43), (30, .union 1600 1544),
  (137, .union 1920 15), (36, .union 1920 124), (11, .union 1921 7), (35, .union 1921 11), (10, .union 1921 518),
  (48, .union 1921 1030), (4, .union 1922 521), (100, .union 1922 1033), (104, .union 1924 78), (46, .union 1928 75),
  (32, .union 1928 122), (26, .union 1928 1030), (40, .union 1952 99), (46, .union 1984 105), (1100, .known 2047),
  (816, .known 2046), (816, .known 2045), (816, .known 2043), (816, .known 2039), (1000, .known 2031),
  (109, .fixed 545 false), (109, .fixed 546 false), (109, .fixed 548 false), (109, .fixed 552 false), (113, .fixed 577 false),
  (113, .fixed 578 false), (113, .fixed 580 false), (113, .fixed 584 false), (109, .fixed 1057 false), (109, .fixed 1058 false),
  (109, .fixed 1060 false), (109, .fixed 1064 false), (113, .fixed 1089 false), (113, .fixed 1090 false), (113, .fixed 1092 false),
  (113, .fixed 1096 false), (175, .fixed 35 false), (175, .fixed 37 false), (175, .fixed 38 false), (175, .fixed 41 false),
  (175, .fixed 42 false), (175, .fixed 44 false), (179, .fixed 67 false), (179, .fixed 69 false), (179, .fixed 70 false),
  (179, .fixed 73 false), (179, .fixed 74 false), (179, .fixed 76 false)]

def fiveTree19Node2 : ShapeUnsat 11 fiveTree19Shape fiveTree19Fix2 :=
  .leaf fiveTree19Combo2 (lpPass_from_binaryGeneric fiveTree19Shape (shapeKnown 11 fiveTree19Shape) fiveTree19Fix2
    fiveTree19Combo2 fiveTree19Slots fiveTree19Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree19Node2

end UnionClosedBoundary.FiniteMask
