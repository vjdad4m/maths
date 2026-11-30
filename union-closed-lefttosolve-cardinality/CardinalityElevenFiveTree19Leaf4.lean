import CardinalityElevenFiveTree19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree19Combo4 : ShapeLPCombo 11 := [
  (12, .score 0), (7, .score 1), (7, .score 2), (4, .score 3), (24, .score 5),
  (11, .score 6), (22, .score 9), (12, .score 10), (3, .union 35 15), (64, .union 67 37),
  (31, .union 69 15), (26, .union 73 38), (53, .union 73 42), (83, .union 77 42), (15, .union 98 7),
  (30, .union 102 11), (53, .union 104 13), (22, .union 108 15), (50, .union 113 15), (54, .union 517 75),
  (19, .union 518 44), (8, .union 518 69), (72, .union 518 73), (23, .union 518 98), (27, .union 519 105),
  (25, .union 521 69), (26, .union 521 102), (81, .union 522 44), (66, .union 522 104), (21, .union 522 106),
  (56, .union 524 106), (43, .union 524 108), (7, .union 526 42), (90, .union 526 100), (12, .union 527 100),
  (6, .union 527 101), (144, .union 545 7), (168, .union 545 11), (168, .union 545 13), (273, .union 545 14),
  (50, .union 545 38), (24, .union 545 46), (123, .union 545 67), (123, .union 545 69), (221, .union 545 70),
  (164, .union 545 71), (40, .union 545 73), (224, .union 545 74), (131, .union 545 75), (241, .union 545 76),
  (102, .union 545 77), (235, .union 545 78), (171, .union 545 79), (64, .union 545 97), (11, .union 545 108),
  (150, .union 545 112), (18, .union 545 113), (117, .union 545 114), (117, .union 545 116), (57, .union 545 118),
  (138, .union 545 120), (22, .union 545 121), (83, .union 545 122), (83, .union 545 124), (26, .union 546 98),
  (4, .union 548 70), (9, .union 552 98), (82, .union 577 545), (120, .union 578 545), (13, .union 579 519),
  (120, .union 580 545), (29, .union 581 518), (79, .union 582 46), (137, .union 584 545), (41, .union 585 545),
  (25, .union 586 515), (37, .union 586 552), (42, .union 588 35), (58, .union 588 38), (7, .union 1027 45),
  (8, .union 1027 110), (17, .union 1027 524), (150, .union 1027 545), (182, .union 1029 545), (220, .union 1030 545),
  (8, .union 1031 42), (150, .union 1031 545), (60, .union 1033 45), (138, .union 1033 545), (237, .union 1034 545),
  (16, .union 1035 517), (108, .union 1035 545), (16, .union 1035 579), (39, .union 1035 586), (29, .union 1036 519),
  (20, .union 1036 523), (185, .union 1036 545), (2, .union 1036 585), (179, .union 1037 545), (228, .union 1038 545),
  (132, .union 1039 545), (59, .union 1057 7), (97, .union 1058 15), (26, .union 1060 11), (17, .union 1060 524),
  (54, .union 1060 545), (31, .union 1062 521), (18, .union 1062 526), (50, .union 1064 35), (30, .union 1064 98),
  (26, .union 1064 526), (8, .union 1064 585), (21, .union 1065 15), (10, .union 1066 11), (9, .union 1066 13),
  (17, .union 1066 74), (34, .union 1066 524), (71, .union 1068 523), (150, .union 1089 545), (189, .union 1090 545),
  (117, .union 1091 545), (30, .union 1092 37), (49, .union 1092 44), (90, .union 1093 41), (167, .union 1094 545),
  (205, .union 1096 545), (138, .union 1097 545), (188, .union 1098 545), (188, .union 1100 545), (66, .union 1120 545),
  (17, .union 1128 609), (71, .union 1136 545), (77, .union 1537 545), (11, .union 1538 517), (101, .union 1538 545),
  (3, .union 1538 546), (23, .union 1539 1092), (47, .union 1540 515), (16, .union 1540 545), (25, .union 1540 548),
  (27, .union 1540 1093), (23, .union 1541 43), (48, .union 1542 521), (25, .union 1542 545), (10, .union 1544 517),
  (87, .union 1544 545), (21, .union 1544 1092), (13, .union 1544 1128), (6, .union 1545 99), (32, .union 1545 515),
  (6, .union 1545 527), (19, .union 1546 545), (65, .union 1546 1092), (9, .union 1546 1124), (45, .union 1548 43),
  (15, .union 1548 46), (12, .union 1548 73), (22, .union 1548 517), (84, .union 1600 545), (32, .union 1602 545),
  (32, .union 1604 545), (53, .union 1608 545), (196, .union 1920 545), (5, .union 1921 13), (58, .union 1921 525),
  (30, .union 1921 545), (153, .union 1922 545), (11, .union 1923 545), (153, .union 1924 545), (11, .union 1925 545),
  (83, .union 1926 545), (179, .union 1928 545), (42, .union 1929 545), (113, .union 1930 545), (113, .union 1932 545),
  (9, .union 1953 515), (103, .union 1984 545), (2, .union 1986 37), (22, .union 1986 39), (24, .union 1988 39),
  (21, .union 1992 41), (33, .union 1992 525), (1100, .known 2047), (741, .known 2046), (856, .known 2045),
  (856, .known 2043), (906, .known 2039), (1000, .known 2031), (9125, .fixed 545 true)]

def fiveTree19Node4 : ShapeUnsat 11 fiveTree19Shape fiveTree19Fix4 :=
  .leaf fiveTree19Combo4 (lpPass_from_binaryGeneric fiveTree19Shape (shapeKnown 11 fiveTree19Shape) fiveTree19Fix4
    fiveTree19Combo4 fiveTree19Slots fiveTree19Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree19Node4

end UnionClosedBoundary.FiniteMask
