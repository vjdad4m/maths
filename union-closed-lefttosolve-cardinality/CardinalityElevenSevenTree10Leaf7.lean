import CardinalityElevenSevenTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree10Combo7 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (16, .score 6), (16, .score 7), (16, .score 9), (16, .score 10), (12, .union 143 95),
  (9, .union 151 79), (91, .union 151 87), (27, .union 157 91), (73, .union 157 93), (18, .union 158 93),
  (82, .union 158 94), (83, .union 195 29), (79, .union 197 27), (117, .union 226 23), (31, .union 226 30),
  (8, .union 227 30), (86, .union 228 30), (64, .union 228 31), (10, .union 229 27), (80, .union 229 31),
  (2, .union 229 202), (34, .union 230 15), (26, .union 232 27), (33, .union 232 31), (23, .union 233 29),
  (83, .union 234 209), (59, .union 236 15), (2, .union 237 226), (7, .union 241 234), (32, .union 241 236),
  (14, .union 242 31), (62, .union 244 233), (56, .union 248 15), (2, .union 252 231), (74, .union 527 198),
  (26, .union 527 202), (83, .union 535 212), (12, .union 535 216), (17, .union 539 216), (26, .union 541 216),
  (17, .union 579 23), (42, .union 582 225), (9, .union 583 205), (9, .union 589 217), (9, .union 598 213),
  (74, .union 600 15), (9, .union 604 79), (77, .union 643 588), (9, .union 645 199), (74, .union 645 594),
  (74, .union 646 585), (9, .union 646 600), (9, .union 647 30), (67, .union 649 240), (7, .union 649 582),
  (9, .union 649 594), (8, .union 650 225), (9, .union 650 593), (9, .union 651 23), (9, .union 652 210),
  (74, .union 652 593), (9, .union 653 93), (83, .union 657 586), (27, .union 658 581), (12, .union 658 596),
  (9, .union 659 29), (17, .union 660 225), (66, .union 660 579), (56, .union 664 581), (9, .union 666 654),
  (9, .union 705 206), (9, .union 706 664), (9, .union 708 15), (9, .union 720 220), (40, .union 1039 542),
  (2, .union 1051 246), (2, .union 1051 249), (9, .union 1053 587), (9, .union 1053 595), (9, .union 1053 602),
  (9, .union 1053 661), (9, .union 1053 665), (5, .union 1054 197), (9, .union 1054 601), (2, .union 1055 235),
  (2, .union 1055 250), (79, .union 1091 30), (83, .union 1093 1054), (9, .union 1095 203), (83, .union 1098 539),
  (9, .union 1101 542), (9, .union 1102 214), (74, .union 1105 541), (9, .union 1106 1053), (9, .union 1107 87),
  (9, .union 1109 585), (26, .union 1112 29), (57, .union 1112 1047), (9, .union 1114 218), (9, .union 1157 597),
  (9, .union 1157 662), (56, .union 1157 1051), (9, .union 1157 1113), (9, .union 1158 211), (9, .union 1158 668),
  (9, .union 1158 1099), (9, .union 1158 1116), (9, .union 1161 1053), (30, .union 1162 23), (43, .union 1164 1047),
  (40, .union 1164 1051), (9, .union 1166 1053), (83, .union 1169 1100), (74, .union 1170 1161), (9, .union 1171 1110),
  (51, .union 1172 1039), (6, .union 1174 643), (3, .union 1174 1094), (2, .union 1176 238), (2, .union 1176 243),
  (71, .union 1176 596), (9, .union 1176 1165), (2, .union 1177 245), (9, .union 1178 1105), (6, .union 1217 588),
  (3, .union 1217 658), (9, .union 1218 664), (9, .union 1220 30), (9, .union 1224 155), (9, .union 1232 1094),
  (51, .union 1248 542), (16, .union 1248 650), (9, .union 1248 1180), (83, .union 1539 240), (83, .union 1541 201),
  (74, .union 1542 210), (9, .union 1542 1163), (9, .union 1543 1159), (74, .union 1545 1106), (9, .union 1545 1170),
  (12, .union 1546 543), (38, .union 1546 1108), (33, .union 1546 1172), (9, .union 1547 664), (83, .union 1548 225),
  (9, .union 1549 155), (9, .union 1550 650), (12, .union 1553 159), (14, .union 1553 736), (9, .union 1553 1055),
  (15, .union 1554 736), (47, .union 1556 736), (9, .union 1557 1039), (83, .union 1560 1155), (9, .union 1601 1053),
  (9, .union 1602 1053), (9, .union 1604 30), (9, .union 1608 1053), (9, .union 1616 650), (6, .union 1665 233),
  (9, .union 1666 1553), (9, .union 1668 1561), (9, .union 1672 1555), (9, .union 1680 198), (59, .union 1793 23),
  (83, .union 1793 227), (9, .union 1793 1558), (34, .union 1794 29), (76, .union 1794 242), (41, .union 1794 658),
  (4, .union 1795 91), (18, .union 1795 94), (60, .union 1795 204), (9, .union 1795 1564), (9, .union 1796 712),
  (71, .union 1796 1094), (70, .union 1796 1097), (24, .union 1797 204), (29, .union 1797 216), (29, .union 1797 244),
  (9, .union 1797 1562), (57, .union 1798 230), (34, .union 1798 582), (2, .union 1799 650), (69, .union 1800 91),
  (82, .union 1800 155), (56, .union 1801 202), (35, .union 1801 1556), (91, .union 1802 232), (2, .union 1803 1553),
  (54, .union 1804 1162), (37, .union 1804 1553), (2, .union 1805 1556), (2, .union 1806 650), (88, .union 1808 143),
  (4, .union 1808 1091), (14, .union 1808 1097), (45, .union 1808 1108), (80, .union 1809 79), (7, .union 1809 1177),
  (3, .union 1809 1665), (25, .union 1810 27), (57, .union 1810 29), (9, .union 1810 1173), (2, .union 1811 242),
  (51, .union 1812 241), (35, .union 1812 248), (5, .union 1812 535), (2, .union 1813 1054), (2, .union 1814 27),
  (91, .union 1816 27), (2, .union 1817 1054), (2, .union 1818 1158), (2, .union 1820 79), (7, .union 1856 650),
  (69, .union 1856 1554), (9, .union 1920 590), (21, .union 1920 650), (45, .union 1920 1158), (1100, .known 2047),
  (844, .known 2046), (844, .known 2045), (844, .known 2043), (844, .known 2039), (844, .known 2031),
  (1000, .known 2015), (1000, .known 1791), (186, .fixed 67 false), (186, .fixed 69 false), (186, .fixed 70 false),
  (186, .fixed 73 false), (186, .fixed 74 false), (186, .fixed 76 false), (186, .fixed 81 false), (186, .fixed 82 false),
  (186, .fixed 84 false), (186, .fixed 88 false), (186, .fixed 131 false), (186, .fixed 133 false), (186, .fixed 134 false),
  (186, .fixed 137 false), (186, .fixed 138 false), (186, .fixed 140 false), (186, .fixed 145 false), (186, .fixed 146 false),
  (186, .fixed 148 false), (186, .fixed 152 false), (186, .fixed 515 false), (186, .fixed 517 false), (186, .fixed 518 false),
  (186, .fixed 521 false), (186, .fixed 522 false), (186, .fixed 524 false), (186, .fixed 529 false), (186, .fixed 530 false),
  (186, .fixed 532 false), (186, .fixed 536 false), (186, .fixed 1027 false), (186, .fixed 1029 false), (186, .fixed 1030 false),
  (186, .fixed 1033 false), (186, .fixed 1034 false), (186, .fixed 1036 false), (186, .fixed 1041 false), (186, .fixed 1042 false),
  (186, .fixed 1044 false), (186, .fixed 1048 false), (128, .fixed 577 false), (128, .fixed 578 false), (128, .fixed 580 false),
  (128, .fixed 584 false), (128, .fixed 592 false), (128, .fixed 641 false), (128, .fixed 642 false), (128, .fixed 644 false),
  (128, .fixed 648 false), (128, .fixed 656 false), (128, .fixed 1089 false), (128, .fixed 1090 false), (128, .fixed 1092 false),
  (128, .fixed 1096 false), (128, .fixed 1104 false), (128, .fixed 1153 false), (128, .fixed 1154 false), (128, .fixed 1156 false),
  (128, .fixed 1160 false), (128, .fixed 1168 false), (244, .fixed 7 false), (244, .fixed 11 false), (244, .fixed 13 false),
  (244, .fixed 14 false), (244, .fixed 19 false), (244, .fixed 21 false), (244, .fixed 22 false), (244, .fixed 25 false),
  (244, .fixed 26 false), (244, .fixed 28 false), (128, .fixed 193 false), (128, .fixed 194 false), (128, .fixed 196 false),
  (128, .fixed 200 false), (128, .fixed 208 false), (128, .fixed 1537 false), (128, .fixed 1538 false), (128, .fixed 1540 false),
  (128, .fixed 1544 false), (128, .fixed 1552 false), (70, .fixed 704 false), (70, .fixed 1216 false), (70, .fixed 1600 false),
  (70, .fixed 1664 false), (180, .fixed 224 false), (180, .fixed 1792 false), (158, .fixed 71 false), (158, .fixed 75 false),
  (158, .fixed 77 false), (158, .fixed 78 false), (158, .fixed 83 false), (158, .fixed 85 false), (158, .fixed 86 false),
  (158, .fixed 89 false), (158, .fixed 90 false), (158, .fixed 92 false), (158, .fixed 135 false), (158, .fixed 139 false),
  (158, .fixed 141 false), (158, .fixed 142 false), (158, .fixed 147 false), (158, .fixed 149 false), (158, .fixed 150 false),
  (158, .fixed 153 false), (158, .fixed 154 false), (158, .fixed 156 false), (158, .fixed 519 false), (158, .fixed 523 false),
  (158, .fixed 525 false), (158, .fixed 526 false), (158, .fixed 531 false), (158, .fixed 533 false), (158, .fixed 534 false),
  (158, .fixed 537 false), (158, .fixed 538 false), (158, .fixed 540 false), (158, .fixed 1031 false), (158, .fixed 1035 false),
  (158, .fixed 1037 false), (158, .fixed 1038 false), (158, .fixed 1043 false), (158, .fixed 1045 false), (158, .fixed 1046 false),
  (158, .fixed 1049 false), (158, .fixed 1050 false), (158, .fixed 1052 false)]

def sevenTree10Node7 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix7 :=
  .leaf sevenTree10Combo7 (lpPass_from_elevenFast sevenTree10Shape (shapeKnown 11 sevenTree10Shape) sevenTree10Fix7
    sevenTree10Combo7 sevenTree10Slots sevenTree10Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree10Node7

end UnionClosedBoundary.FiniteMask
