import CardinalityElevenSixTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree10Combo3 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (8, .score 3), (8, .score 4),
  (14, .score 6), (12, .score 7), (22, .score 10), (42, .union 78 7), (42, .union 85 7),
  (123, .union 90 7), (41, .union 92 7), (4, .union 135 91), (4, .union 135 92), (4, .union 135 94),
  (4, .union 139 93), (57, .union 141 83), (25, .union 141 89), (78, .union 149 92), (94, .union 154 7),
  (47, .union 156 7), (39, .union 193 21), (55, .union 193 26), (4, .union 194 11), (39, .union 194 14),
  (39, .union 194 21), (42, .union 194 29), (50, .union 195 7), (35, .union 196 7), (39, .union 196 13),
  (43, .union 197 26), (6, .union 197 30), (126, .union 200 7), (19, .union 200 23), (88, .union 202 7),
  (66, .union 204 19), (104, .union 208 11), (39, .union 208 22), (88, .union 210 7), (88, .union 212 7),
  (126, .union 216 7), (110, .union 224 7), (26, .union 224 13), (31, .union 224 21), (55, .union 224 22),
  (125, .union 225 28), (160, .union 226 25), (15, .union 227 11), (34, .union 227 19), (29, .union 228 13),
  (55, .union 228 14), (27, .union 228 30), (50, .union 229 28), (50, .union 230 27), (159, .union 232 7),
  (39, .union 233 11), (96, .union 234 7), (77, .union 236 23), (19, .union 236 30), (198, .union 240 7),
  (17, .union 241 13), (24, .union 241 21), (19, .union 241 31), (79, .union 242 14), (17, .union 242 28),
  (57, .union 244 7), (39, .union 244 15), (142, .union 248 7), (19, .union 1027 83), (28, .union 1027 198),
  (77, .union 1029 201), (22, .union 1030 198), (106, .union 1033 7), (24, .union 1034 7), (72, .union 1034 19),
  (10, .union 1034 28), (74, .union 1036 22), (32, .union 1036 196), (12, .union 1037 194), (2, .union 1038 200),
  (11, .union 1038 201), (106, .union 1041 7), (24, .union 1042 7), (44, .union 1042 154), (12, .union 1043 26),
  (62, .union 1044 13), (23, .union 1044 25), (22, .union 1044 208), (12, .union 1045 193), (136, .union 1048 7),
  (50, .union 1049 7), (40, .union 1050 7), (42, .union 1052 7), (8, .union 1052 83), (58, .union 1089 7),
  (9, .union 1089 11), (1, .union 1089 23), (67, .union 1090 7), (67, .union 1092 7), (97, .union 1096 7),
  (97, .union 1104 7), (52, .union 1153 7), (42, .union 1154 7), (37, .union 1154 26), (79, .union 1156 7),
  (109, .union 1160 7), (15, .union 1161 7), (15, .union 1162 7), (15, .union 1164 7), (109, .union 1168 7),
  (15, .union 1169 7), (15, .union 1170 7), (53, .union 1176 7), (70, .union 1216 7), (75, .union 1248 7),
  (4, .union 1792 22), (45, .union 1792 27), (23, .union 1792 158), (18, .union 1792 200), (88, .union 1792 209),
  (35, .union 1792 225), (36, .union 1792 241), (93, .union 1793 29), (13, .union 1793 77), (49, .union 1793 228),
  (39, .union 1793 232), (40, .union 1794 27), (97, .union 1794 89), (28, .union 1794 153), (29, .union 1794 196),
  (48, .union 1795 26), (23, .union 1795 155), (22, .union 1795 204), (41, .union 1796 30), (85, .union 1796 75),
  (42, .union 1796 78), (28, .union 1796 1153), (6, .union 1797 26), (29, .union 1797 193), (57, .union 1797 233),
  (13, .union 1798 25), (42, .union 1798 30), (42, .union 1800 85), (85, .union 1800 86), (91, .union 1800 156),
  (15, .union 1800 1172), (52, .union 1801 7), (40, .union 1801 21), (47, .union 1801 71), (128, .union 1802 7),
  (11, .union 1802 1050), (16, .union 1804 7), (72, .union 1804 77), (38, .union 1804 1042), (12, .union 1804 1046),
  (100, .union 1808 150), (110, .union 1808 153), (23, .union 1808 157), (139, .union 1809 7), (43, .union 1810 7),
  (96, .union 1810 139), (15, .union 1812 7), (24, .union 1812 142), (100, .union 1812 147), (185, .union 1816 7),
  (50, .union 1817 7), (61, .union 1818 7), (50, .union 1820 7), (183, .union 1856 7), (71, .union 1857 7),
  (6, .union 1857 25), (27, .union 1858 7), (50, .union 1858 135), (17, .union 1860 141), (22, .union 1860 149),
  (37, .union 1860 1798), (124, .union 1864 7), (124, .union 1872 7), (168, .union 1920 7), (30, .union 1920 1027),
  (58, .union 1921 15), (38, .union 1921 142), (41, .union 1922 7), (55, .union 1922 1030), (46, .union 1924 7),
  (38, .union 1924 142), (12, .union 1924 1035), (142, .union 1928 7), (142, .union 1936 7), (81, .union 1984 7),
  (87, .union 2016 7), (1100, .known 2047), (743, .known 2046), (743, .known 2045), (743, .known 2043),
  (831, .known 2039), (831, .known 2031), (1000, .known 2015), (133, .fixed 67 false), (133, .fixed 69 false),
  (133, .fixed 70 false), (163, .fixed 73 false), (163, .fixed 74 false), (163, .fixed 76 false), (163, .fixed 81 false),
  (163, .fixed 82 false), (163, .fixed 84 false), (192, .fixed 88 false), (145, .fixed 131 false), (145, .fixed 133 false),
  (145, .fixed 134 false), (175, .fixed 137 false), (175, .fixed 138 false), (175, .fixed 140 false), (175, .fixed 145 false),
  (175, .fixed 146 false), (175, .fixed 148 false), (204, .fixed 152 false), (5166, .fixed 7 true)]

def sixTree10Node3 : ShapeUnsat 11 sixTree10Shape sixTree10Fix3 :=
  .leaf sixTree10Combo3 (lpPass_from_elevenFast sixTree10Shape (shapeKnown 11 sixTree10Shape) sixTree10Fix3
    sixTree10Combo3 sixTree10Slots sixTree10Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree10Node3

end UnionClosedBoundary.FiniteMask
