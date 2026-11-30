import CardinalityElevenFiveTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree1Combo3 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (8, .score 3), (8, .score 4),
  (16, .score 5), (12, .score 9), (10, .score 10), (3, .union 19 13), (80, .union 30 7),
  (183, .union 98 7), (40, .union 100 25), (12, .union 100 26), (204, .union 104 7), (70, .union 105 21),
  (209, .union 112 7), (2, .union 112 27), (5, .union 112 107), (10, .union 113 11), (74, .union 114 11),
  (5, .union 114 110), (93, .union 116 106), (216, .union 120 7), (65, .union 121 7), (19, .union 121 106),
  (84, .union 122 7), (46, .union 523 7), (46, .union 525 7), (31, .union 526 7), (16, .union 526 101),
  (43, .union 531 7), (43, .union 533 7), (43, .union 534 7), (112, .union 537 7), (38, .union 538 7),
  (73, .union 538 100), (112, .union 540 7), (207, .union 608 7), (61, .union 609 14), (44, .union 609 26),
  (8, .union 609 28), (11, .union 610 23), (14, .union 610 97), (5, .union 610 109), (84, .union 610 124),
  (50, .union 612 7), (64, .union 612 26), (183, .union 616 7), (43, .union 618 7), (43, .union 620 7),
  (179, .union 624 7), (39, .union 625 7), (39, .union 626 7), (123, .union 632 7), (59, .union 1035 114),
  (48, .union 1037 7), (11, .union 1037 100), (59, .union 1038 7), (27, .union 1043 7), (28, .union 1043 25),
  (29, .union 1045 7), (26, .union 1045 25), (56, .union 1046 7), (118, .union 1049 7), (6, .union 1049 101),
  (52, .union 1050 108), (18, .union 1050 112), (55, .union 1050 116), (124, .union 1052 7), (180, .union 1120 7),
  (38, .union 1120 11), (46, .union 1121 25), (51, .union 1121 28), (30, .union 1121 108), (99, .union 1122 22),
  (28, .union 1122 26), (59, .union 1124 7), (25, .union 1124 97), (27, .union 1124 108), (16, .union 1124 113),
  (196, .union 1128 7), (59, .union 1129 7), (59, .union 1130 7), (86, .union 1132 7), (192, .union 1136 7),
  (54, .union 1137 7), (54, .union 1140 7), (138, .union 1144 7), (17, .union 1537 7), (69, .union 1537 13),
  (28, .union 1537 26), (21, .union 1537 617), (136, .union 1538 7), (22, .union 1539 102), (69, .union 1540 14),
  (67, .union 1540 97), (22, .union 1541 27), (22, .union 1542 617), (190, .union 1544 7), (91, .union 1545 19),
  (86, .union 1546 7), (5, .union 1546 105), (16, .union 1548 7), (75, .union 1548 99), (187, .union 1552 7),
  (27, .union 1553 97), (60, .union 1553 102), (30, .union 1554 7), (15, .union 1554 15), (42, .union 1554 108),
  (80, .union 1556 7), (7, .union 1556 99), (156, .union 1560 7), (158, .union 1632 7), (13, .union 1633 7),
  (13, .union 1634 7), (13, .union 1636 7), (97, .union 1640 7), (93, .union 1648 7), (59, .union 1920 13),
  (34, .union 1920 19), (4, .union 1920 25), (80, .union 1920 29), (122, .union 1920 113), (42, .union 1921 7),
  (107, .union 1921 28), (36, .union 1921 106), (28, .union 1922 22), (50, .union 1922 97), (103, .union 1922 103),
  (3, .union 1922 106), (10, .union 1923 28), (185, .union 1924 7), (10, .union 1925 21), (10, .union 1926 114),
  (269, .union 1928 7), (33, .union 1929 104), (76, .union 1929 105), (105, .union 1930 7), (4, .union 1930 26),
  (22, .union 1932 7), (37, .union 1932 25), (4, .union 1932 28), (46, .union 1932 100), (204, .union 1936 7),
  (60, .union 1936 101), (48, .union 1937 21), (56, .union 1937 27), (95, .union 1938 7), (9, .union 1938 11),
  (104, .union 1940 7), (203, .union 1944 7), (207, .union 2016 7), (1100, .known 2047), (677, .known 2046),
  (677, .known 2045), (677, .known 2043), (837, .known 2039), (829, .known 2031), (101, .fixed 515 false),
  (101, .fixed 517 false), (101, .fixed 518 false), (155, .fixed 521 false), (155, .fixed 522 false), (155, .fixed 524 false),
  (152, .fixed 529 false), (152, .fixed 530 false), (152, .fixed 532 false), (206, .fixed 536 false), (111, .fixed 1027 false),
  (111, .fixed 1029 false), (111, .fixed 1030 false), (165, .fixed 1033 false), (165, .fixed 1034 false), (165, .fixed 1036 false),
  (162, .fixed 1041 false), (162, .fixed 1042 false), (162, .fixed 1044 false), (216, .fixed 1048 false), (6643, .fixed 7 true)]

def fiveTree1Node3 : ShapeUnsat 11 fiveTree1Shape fiveTree1Fix3 :=
  .leaf fiveTree1Combo3 (lpPass_from_binaryGeneric fiveTree1Shape (shapeKnown 11 fiveTree1Shape) fiveTree1Fix3
    fiveTree1Combo3 fiveTree1Slots fiveTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree1Node3

end UnionClosedBoundary.FiniteMask
