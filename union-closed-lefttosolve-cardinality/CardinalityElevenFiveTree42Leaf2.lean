import CardinalityElevenFiveTree42Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree42Combo2 : ShapeLPCombo 11 := [
  (12, .score 0), (5, .score 1), (14, .score 3), (14, .score 4), (14, .score 6),
  (14, .score 7), (14, .score 9), (14, .score 10), (42, .union 131 26), (58, .union 131 28),
  (10, .union 131 75), (69, .union 139 92), (90, .union 147 94), (2, .union 153 93), (47, .union 193 26),
  (33, .union 193 28), (42, .union 194 19), (75, .union 194 28), (65, .union 202 29), (31, .union 224 11),
  (22, .union 224 28), (25, .union 225 30), (83, .union 225 154), (100, .union 226 27), (17, .union 227 201),
  (10, .union 232 157), (10, .union 233 227), (90, .union 234 156), (25, .union 242 11), (14, .union 242 30),
  (42, .union 515 193), (58, .union 515 224), (83, .union 523 210), (17, .union 523 225), (17, .union 531 225),
  (17, .union 537 195), (83, .union 538 227), (10, .union 541 195), (72, .union 542 195), (5, .union 584 19),
  (11, .union 592 540), (39, .union 643 11), (20, .union 648 26), (78, .union 648 67), (3, .union 648 515),
  (108, .union 656 67), (17, .union 705 242), (72, .union 706 158), (10, .union 706 241), (35, .union 736 156),
  (17, .union 736 209), (85, .union 1027 584), (1, .union 1027 592), (17, .union 1035 593), (83, .union 1043 650),
  (83, .union 1050 579), (9, .union 1091 11), (17, .union 1091 657), (73, .union 1091 1052), (58, .union 1096 25),
  (33, .union 1096 75), (17, .union 1096 1049), (2, .union 1097 643), (83, .union 1098 531), (64, .union 1104 25),
  (42, .union 1104 515), (3, .union 1104 1097), (17, .union 1105 643), (23, .union 1106 31), (17, .union 1106 585),
  (42, .union 1106 1027), (24, .union 1155 11), (76, .union 1155 594), (81, .union 1160 19), (17, .union 1161 1035),
  (63, .union 1162 26), (17, .union 1162 28), (64, .union 1168 592), (11, .union 1168 1052), (17, .union 1169 579),
  (65, .union 1170 540), (17, .union 1217 30), (17, .union 1218 649), (2, .union 1218 1162), (53, .union 1248 31),
  (7, .union 1248 594), (65, .union 1248 1035), (10, .union 1249 30), (77, .union 1250 29), (12, .union 1250 1097),
  (32, .union 1537 592), (90, .union 1537 738), (48, .union 1538 30), (18, .union 1538 584), (42, .union 1538 643),
  (1, .union 1538 1168), (63, .union 1538 1218), (48, .union 1539 30), (34, .union 1539 31), (17, .union 1539 542),
  (17, .union 1545 1170), (1, .union 1546 227), (82, .union 1546 232), (17, .union 1553 202), (72, .union 1554 224),
  (10, .union 1554 1053), (17, .union 1601 226), (33, .union 1602 232), (8, .union 1602 240), (42, .union 1602 515),
  (17, .union 1665 226), (62, .union 1666 83), (21, .union 1666 1168), (58, .union 1792 11), (58, .union 1792 19),
  (56, .union 1792 194), (33, .union 1792 242), (44, .union 1793 30), (58, .union 1793 75), (41, .union 1793 226),
  (17, .union 1794 89), (46, .union 1794 92), (10, .union 1794 147), (36, .union 1794 736), (10, .union 1794 737),
  (40, .union 1794 1052), (47, .union 1794 1054), (39, .union 1795 540), (14, .union 1795 586), (15, .union 1800 153),
  (83, .union 1800 658), (16, .union 1800 1054), (6, .union 1801 131), (83, .union 1802 90), (7, .union 1802 648),
  (8, .union 1808 93), (117, .union 1808 240), (10, .union 1809 540), (17, .union 1810 158), (68, .union 1810 586),
  (4, .union 1810 1801), (60, .union 1856 131), (22, .union 1856 224), (32, .union 1856 226), (11, .union 1856 1800),
  (10, .union 1857 131), (31, .union 1858 139), (58, .union 1858 1795), (38, .union 1920 83), (58, .union 1920 1027),
  (17, .union 1920 1043), (11, .union 1920 1168), (10, .union 1921 92), (37, .union 1922 736), (26, .union 1922 1054),
  (27, .union 1922 1160), (1100, .known 2047), (749, .known 2046), (901, .known 2045), (1000, .known 2043),
  (1000, .known 2015), (1000, .known 1791), (122, .fixed 73 false), (173, .fixed 74 false), (122, .fixed 81 false),
  (173, .fixed 82 false), (122, .fixed 137 false), (173, .fixed 138 false), (122, .fixed 145 false), (173, .fixed 146 false),
  (122, .fixed 521 false), (173, .fixed 522 false), (122, .fixed 529 false), (173, .fixed 530 false), (122, .fixed 577 false),
  (173, .fixed 578 false), (122, .fixed 641 false), (173, .fixed 642 false), (122, .fixed 1033 false), (173, .fixed 1034 false),
  (122, .fixed 1041 false), (173, .fixed 1042 false), (122, .fixed 1089 false), (173, .fixed 1090 false), (122, .fixed 1153 false),
  (173, .fixed 1154 false), (108, .fixed 88 false), (108, .fixed 152 false), (108, .fixed 200 false), (108, .fixed 208 false),
  (108, .fixed 536 false), (108, .fixed 704 false), (108, .fixed 1048 false), (108, .fixed 1216 false), (108, .fixed 1544 false),
  (108, .fixed 1552 false), (108, .fixed 1600 false), (108, .fixed 1664 false)]

def fiveTree42Node2 : ShapeUnsat 11 fiveTree42Shape fiveTree42Fix2 :=
  .leaf fiveTree42Combo2 (lpPass_from_binaryGeneric fiveTree42Shape (shapeKnown 11 fiveTree42Shape) fiveTree42Fix2
    fiveTree42Combo2 fiveTree42Slots fiveTree42Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree42Node2

end UnionClosedBoundary.FiniteMask
