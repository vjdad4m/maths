import CardinalityElevenFiveTree42Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree42Combo4 : ShapeLPCombo 11 := [
  (112, .score 0), (55, .score 1), (175, .score 3), (112, .score 4), (175, .score 6),
  (112, .score 7), (112, .score 9), (146, .score 10), (920, .union 82 73), (214, .union 83 31),
  (349, .union 90 31), (300, .union 92 75), (316, .union 94 73), (370, .union 131 28), (920, .union 131 73),
  (236, .union 131 82), (186, .union 131 92), (316, .union 138 82), (604, .union 138 88), (360, .union 138 92),
  (1549, .union 145 73), (1784, .union 146 73), (856, .union 147 73), (165, .union 152 88), (236, .union 153 131),
  (503, .union 193 28), (377, .union 195 30), (437, .union 195 31), (989, .union 224 11), (370, .union 225 19),
  (1011, .union 226 26), (909, .union 226 27), (189, .union 227 200), (316, .union 234 25), (461, .union 240 28),
  (575, .union 240 30), (221, .union 241 11), (925, .union 242 29), (154, .union 515 26), (1000, .union 515 158),
  (236, .union 515 193), (370, .union 515 224), (75, .union 515 242), (668, .union 521 210), (632, .union 522 224),
  (150, .union 522 241), (371, .union 529 157), (465, .union 530 193), (236, .union 530 194), (370, .union 530 240),
  (103, .union 531 29), (1139, .union 531 208), (227, .union 531 209), (82, .union 536 19), (811, .union 538 227),
  (267, .union 540 11), (370, .union 540 154), (95, .union 540 195), (349, .union 540 202), (241, .union 540 210),
  (1000, .union 542 225), (236, .union 577 19), (968, .union 577 30), (282, .union 578 25), (920, .union 578 73),
  (909, .union 579 536), (349, .union 586 81), (1205, .union 592 73), (345, .union 593 73), (50, .union 593 75),
  (909, .union 594 73), (1549, .union 641 73), (1599, .union 642 73), (205, .union 642 74), (236, .union 642 521),
  (185, .union 643 29), (1041, .union 643 73), (242, .union 643 541), (1205, .union 648 19), (378, .union 650 81),
  (294, .union 650 584), (1640, .union 656 73), (954, .union 657 73), (236, .union 658 650), (394, .union 664 73),
  (371, .union 668 73), (193, .union 704 29), (165, .union 704 200), (846, .union 704 232), (227, .union 705 26),
  (167, .union 705 209), (414, .union 706 200), (7, .union 706 584), (394, .union 720 73), (539, .union 736 154),
  (867, .union 736 156), (1000, .union 738 73), (533, .union 744 73), (371, .union 752 73), (607, .union 1027 25),
  (530, .union 1027 73), (264, .union 1027 521), (403, .union 1027 578), (343, .union 1033 523), (129, .union 1033 541),
  (1269, .union 1034 529), (98, .union 1034 538), (2, .union 1034 650), (131, .union 1035 537), (365, .union 1035 649),
  (449, .union 1041 67), (955, .union 1041 73), (1804, .union 1042 73), (158, .union 1043 67), (668, .union 1043 73),
  (81, .union 1043 522), (258, .union 1043 523), (500, .union 1048 73), (91, .union 1049 641), (308, .union 1050 523),
  (297, .union 1050 530), (1102, .union 1052 73), (657, .union 1089 28), (30, .union 1089 649), (762, .union 1090 73),
  (607, .union 1090 530), (204, .union 1091 515), (264, .union 1091 537), (83, .union 1091 540), (64, .union 1096 530),
  (469, .union 1096 1048), (46, .union 1098 522), (411, .union 1104 73), (557, .union 1104 74), (54, .union 1105 73),
  (36, .union 1105 521), (606, .union 1106 73), (952, .union 1153 73), (342, .union 1153 81), (110, .union 1153 1035),
  (1804, .union 1154 73), (668, .union 1155 73), (497, .union 1155 1033), (969, .union 1160 73), (606, .union 1162 522),
  (1404, .union 1168 73), (651, .union 1169 73), (1165, .union 1170 73), (148, .union 1216 19), (607, .union 1216 67),
  (214, .union 1216 536), (91, .union 1217 81), (606, .union 1218 73), (1102, .union 1248 73), (629, .union 1250 73),
  (1404, .union 1537 73), (1804, .union 1538 73), (1165, .union 1539 73), (48, .union 1544 73), (407, .union 1544 74),
  (45, .union 1544 81), (469, .union 1544 584), (91, .union 1545 1161), (606, .union 1546 658), (1369, .union 1552 194),
  (35, .union 1552 1054), (459, .union 1553 658), (191, .union 1553 1089), (212, .union 1554 26), (539, .union 1554 156),
  (66, .union 1554 208), (294, .union 1554 737), (55, .union 1554 1091), (77, .union 1555 737), (91, .union 1560 1232),
  (468, .union 1600 73), (455, .union 1600 83), (45, .union 1600 153), (91, .union 1601 131), (109, .union 1602 73),
  (241, .union 1602 83), (256, .union 1602 146), (91, .union 1616 522), (1404, .union 1664 73), (651, .union 1665 73),
  (1165, .union 1666 73), (77, .union 1667 658), (91, .union 1672 73), (127, .union 1680 11), (36, .union 1680 225),
  (488, .union 1680 706), (91, .union 1728 658), (1191, .union 1792 73), (909, .union 1792 139), (91, .union 1792 145),
  (67, .union 1793 73), (132, .union 1793 82), (325, .union 1793 138), (613, .union 1793 147), (512, .union 1793 152),
  (13, .union 1793 153), (390, .union 1794 67), (1686, .union 1794 73), (100, .union 1794 153), (1313, .union 1795 73),
  (1102, .union 1800 73), (629, .union 1802 137), (1662, .union 1808 73), (684, .union 1809 73), (1313, .union 1810 73),
  (576, .union 1856 137), (527, .union 1856 152), (629, .union 1858 73), (1662, .union 1920 73), (684, .union 1921 73),
  (1313, .union 1922 73), (594, .union 1936 1054), (90, .union 1936 1089), (11000, .known 2047), (7640, .known 2046),
  (8841, .known 2045), (10000, .known 2043), (10000, .known 2015), (10000, .known 1791), (57760, .fixed 73 true)]

def fiveTree42Node4 : ShapeUnsat 11 fiveTree42Shape fiveTree42Fix4 :=
  .leaf fiveTree42Combo4 (lpPass_from_binaryGeneric fiveTree42Shape (shapeKnown 11 fiveTree42Shape) fiveTree42Fix4
    fiveTree42Combo4 fiveTree42Slots fiveTree42Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree42Node4

end UnionClosedBoundary.FiniteMask
