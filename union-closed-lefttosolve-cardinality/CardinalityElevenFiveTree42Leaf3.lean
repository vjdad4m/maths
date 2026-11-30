import CardinalityElevenFiveTree42Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree42Combo3 : ShapeLPCombo 11 := [
  (6, .score 0), (7, .score 1), (17, .score 3), (17, .score 4), (17, .score 6),
  (13, .score 7), (12, .score 9), (12, .score 10), (82, .union 88 19), (100, .union 88 31),
  (4, .union 89 30), (2, .union 92 83), (49, .union 131 28), (172, .union 131 88), (53, .union 139 92),
  (17, .union 147 67), (104, .union 147 88), (13, .union 152 11), (64, .union 152 88), (34, .union 153 88),
  (63, .union 193 30), (5, .union 194 19), (57, .union 194 26), (53, .union 194 28), (7, .union 200 157),
  (34, .union 209 201), (23, .union 210 19), (62, .union 224 11), (54, .union 224 28), (85, .union 226 156),
  (23, .union 227 154), (24, .union 227 157), (30, .union 233 27), (17, .union 234 208), (10, .union 240 195),
  (21, .union 240 227), (53, .union 240 232), (30, .union 241 194), (17, .union 242 200), (60, .union 515 208),
  (9, .union 515 224), (27, .union 515 232), (40, .union 531 225), (87, .union 531 226), (45, .union 536 224),
  (37, .union 536 515), (40, .union 537 195), (83, .union 579 29), (33, .union 584 19), (37, .union 592 515),
  (17, .union 648 592), (4, .union 649 19), (27, .union 704 11), (23, .union 704 202), (27, .union 704 584),
  (27, .union 704 592), (17, .union 705 158), (53, .union 705 200), (22, .union 706 540), (38, .union 706 541),
  (121, .union 736 523), (47, .union 737 29), (37, .union 1027 26), (54, .union 1027 650), (52, .union 1027 656),
  (69, .union 1035 540), (58, .union 1035 643), (25, .union 1043 542), (40, .union 1043 579), (62, .union 1043 738),
  (40, .union 1049 643), (59, .union 1052 643), (23, .union 1091 594), (21, .union 1096 584), (24, .union 1096 585),
  (37, .union 1096 1027), (9, .union 1097 19), (19, .union 1097 586), (30, .union 1098 657), (10, .union 1104 586),
  (37, .union 1104 1027), (6, .union 1105 523), (5, .union 1105 650), (30, .union 1106 649), (23, .union 1155 29),
  (75, .union 1155 30), (4, .union 1155 579), (55, .union 1155 648), (13, .union 1160 28), (3, .union 1160 515),
  (28, .union 1160 593), (7, .union 1161 594), (64, .union 1161 1091), (12, .union 1162 593), (32, .union 1168 648),
  (32, .union 1168 1052), (41, .union 1168 1091), (70, .union 1169 67), (43, .union 1170 11), (16, .union 1170 585),
  (52, .union 1216 11), (53, .union 1216 515), (12, .union 1217 1097), (30, .union 1248 27), (91, .union 1248 75),
  (30, .union 1249 27), (36, .union 1249 649), (8, .union 1249 1027), (47, .union 1250 1162), (99, .union 1537 25),
  (53, .union 1537 656), (34, .union 1537 1104), (31, .union 1538 25), (30, .union 1538 538), (58, .union 1538 1217),
  (60, .union 1538 1218), (32, .union 1539 657), (82, .union 1539 1048), (30, .union 1539 1050), (21, .union 1539 1105),
  (110, .union 1544 67), (62, .union 1545 1160), (15, .union 1545 1250), (28, .union 1546 737), (38, .union 1546 1053),
  (8, .union 1547 193), (28, .union 1552 26), (23, .union 1552 224), (60, .union 1552 658), (52, .union 1553 227),
  (25, .union 1553 1054), (66, .union 1554 225), (8, .union 1555 227), (110, .union 1600 88), (77, .union 1601 88),
  (66, .union 1602 88), (8, .union 1603 1105), (134, .union 1664 88), (107, .union 1665 88), (96, .union 1666 88),
  (45, .union 1667 225), (9, .union 1672 88), (9, .union 1680 657), (9, .union 1728 227), (143, .union 1792 88),
  (82, .union 1792 193), (225, .union 1793 88), (215, .union 1794 88), (189, .union 1795 88), (4, .union 1800 83),
  (124, .union 1800 88), (72, .union 1801 83), (10, .union 1801 88), (6, .union 1802 83), (64, .union 1802 88),
  (8, .union 1808 83), (68, .union 1808 139), (10, .union 1808 195), (4, .union 1808 232), (83, .union 1809 88),
  (70, .union 1810 88), (59, .union 1856 195), (32, .union 1856 225), (37, .union 1856 1808), (83, .union 1857 88),
  (70, .union 1858 88), (158, .union 1920 88), (120, .union 1921 88), (107, .union 1922 88), (42, .union 1923 19),
  (2, .union 1923 195), (1100, .known 2047), (882, .known 2046), (857, .known 2045), (1000, .known 2043),
  (1000, .known 2015), (1000, .known 1791), (129, .fixed 73 false), (121, .fixed 74 false), (129, .fixed 81 false),
  (121, .fixed 82 false), (153, .fixed 137 false), (145, .fixed 138 false), (153, .fixed 145 false), (145, .fixed 146 false),
  (158, .fixed 521 false), (150, .fixed 522 false), (158, .fixed 529 false), (150, .fixed 530 false), (158, .fixed 577 false),
  (150, .fixed 578 false), (181, .fixed 641 false), (173, .fixed 642 false), (158, .fixed 1033 false), (150, .fixed 1034 false),
  (158, .fixed 1041 false), (150, .fixed 1042 false), (158, .fixed 1089 false), (150, .fixed 1090 false), (181, .fixed 1153 false),
  (173, .fixed 1154 false), (2760, .fixed 88 true)]

def fiveTree42Node3 : ShapeUnsat 11 fiveTree42Shape fiveTree42Fix3 :=
  .leaf fiveTree42Combo3 (lpPass_from_binaryGeneric fiveTree42Shape (shapeKnown 11 fiveTree42Shape) fiveTree42Fix3
    fiveTree42Combo3 fiveTree42Slots fiveTree42Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree42Node3

end UnionClosedBoundary.FiniteMask
