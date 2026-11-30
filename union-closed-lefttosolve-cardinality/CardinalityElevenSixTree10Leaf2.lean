import CardinalityElevenSixTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree10Combo2 : ShapeLPCombo 11 := [
  (79, .score 0), (78, .score 1), (78, .score 2), (73, .score 3), (67, .score 4),
  (164, .score 6), (164, .score 7), (298, .score 10), (442, .union 135 75), (841, .union 135 89),
  (129, .union 139 75), (181, .union 139 83), (1149, .union 139 85), (129, .union 141 77), (89, .union 141 90),
  (183, .union 142 85), (452, .union 142 94), (815, .union 143 79), (66, .union 147 83), (325, .union 147 87),
  (934, .union 147 91), (66, .union 149 85), (454, .union 149 92), (662, .union 149 93), (145, .union 150 71),
  (57, .union 150 86), (160, .union 150 92), (272, .union 150 93), (492, .union 150 94), (160, .union 151 86),
  (553, .union 151 87), (186, .union 194 71), (119, .union 200 198), (10, .union 216 193), (487, .union 224 23),
  (91, .union 224 156), (1342, .union 225 29), (1350, .union 226 31), (118, .union 227 90), (107, .union 227 198),
  (584, .union 228 75), (739, .union 228 155), (203, .union 229 227), (46, .union 230 153), (636, .union 230 209),
  (207, .union 232 15), (384, .union 232 31), (703, .union 232 86), (102, .union 232 209), (200, .union 233 198),
  (243, .union 233 229), (276, .union 234 27), (219, .union 234 196), (243, .union 234 227), (189, .union 236 83),
  (536, .union 236 195), (13, .union 236 202), (91, .union 240 154), (648, .union 240 158), (230, .union 241 158),
  (223, .union 241 198), (169, .union 241 229), (378, .union 242 89), (96, .union 242 197), (158, .union 242 212),
  (169, .union 242 241), (22, .union 244 29), (592, .union 248 83), (818, .union 1027 193), (96, .union 1029 193),
  (722, .union 1029 196), (353, .union 1030 200), (471, .union 1030 204), (207, .union 1031 89), (854, .union 1033 208),
  (113, .union 1034 85), (383, .union 1034 208), (365, .union 1034 212), (254, .union 1035 23), (539, .union 1036 29),
  (89, .union 1036 71), (233, .union 1036 216), (254, .union 1037 83), (228, .union 1038 83), (34, .union 1038 153),
  (429, .union 1041 30), (466, .union 1041 92), (218, .union 1042 154), (355, .union 1042 156), (328, .union 1042 201),
  (305, .union 1043 77), (104, .union 1044 195), (545, .union 1044 197), (251, .union 1044 216), (305, .union 1045 75),
  (313, .union 1046 202), (716, .union 1048 194), (220, .union 1048 196), (351, .union 1049 202), (359, .union 1050 201),
  (257, .union 1052 15), (103, .union 1052 248), (217, .union 1089 193), (224, .union 1090 27), (224, .union 1092 212),
  (260, .union 1096 153), (299, .union 1104 216), (200, .union 1153 92), (18, .union 1153 202), (61, .union 1154 27),
  (163, .union 1154 248), (224, .union 1156 204), (260, .union 1160 194), (286, .union 1168 92), (14, .union 1168 193),
  (1191, .union 1792 154), (725, .union 1792 200), (547, .union 1793 27), (426, .union 1793 29), (638, .union 1793 30),
  (904, .union 1794 30), (168, .union 1794 71), (118, .union 1794 78), (429, .union 1794 224), (994, .union 1795 23),
  (6, .union 1795 86), (671, .union 1796 71), (948, .union 1796 77), (1000, .union 1797 153), (301, .union 1798 90),
  (709, .union 1798 240), (77, .union 1799 77), (548, .union 1800 23), (338, .union 1800 210), (779, .union 1800 244),
  (1057, .union 1801 90), (1066, .union 1802 15), (144, .union 1803 31), (871, .union 1804 27), (195, .union 1804 155),
  (13, .union 1805 15), (131, .union 1805 89), (156, .union 1806 71), (1349, .union 1808 78), (367, .union 1808 157),
  (1119, .union 1809 156), (329, .union 1810 149), (392, .union 1810 150), (408, .union 1810 210), (218, .union 1811 224),
  (833, .union 1812 142), (296, .union 1812 224), (218, .union 1813 153), (230, .union 1814 27), (1186, .union 1816 141),
  (285, .union 1817 233), (297, .union 1818 157), (297, .union 1820 86), (367, .union 1856 30), (296, .union 1856 86),
  (100, .union 1856 151), (83, .union 1856 157), (56, .union 1857 141), (66, .union 1858 151), (66, .union 1860 157),
  (122, .union 1864 157), (185, .union 1872 147), (688, .union 1920 15), (131, .union 1920 135), (27, .union 1920 228),
  (56, .union 1921 229), (66, .union 1922 154), (66, .union 1924 158), (122, .union 1928 27), (185, .union 1936 224),
  (11000, .known 2047), (8344, .known 2046), (8363, .known 2045), (8363, .known 2043), (8471, .known 2039),
  (8591, .known 2031), (10000, .known 2015), (1756, .fixed 67 false), (1756, .fixed 69 false), (1762, .fixed 70 false),
  (1792, .fixed 73 false), (1798, .fixed 74 false), (1798, .fixed 76 false), (1832, .fixed 81 false), (1838, .fixed 82 false),
  (1838, .fixed 84 false), (1874, .fixed 88 false), (1756, .fixed 131 false), (1756, .fixed 133 false), (1762, .fixed 134 false),
  (1792, .fixed 137 false), (1798, .fixed 138 false), (1798, .fixed 140 false), (1832, .fixed 145 false), (1838, .fixed 146 false),
  (1838, .fixed 148 false), (1874, .fixed 152 false), (2357, .fixed 7 false), (2393, .fixed 11 false), (2393, .fixed 13 false),
  (2399, .fixed 14 false), (2433, .fixed 19 false), (2433, .fixed 21 false), (2439, .fixed 22 false), (2469, .fixed 25 false),
  (2475, .fixed 26 false), (2475, .fixed 28 false)]

def sixTree10Node2 : ShapeUnsat 11 sixTree10Shape sixTree10Fix2 :=
  .leaf sixTree10Combo2 (lpPass_from_elevenFast sixTree10Shape (shapeKnown 11 sixTree10Shape) sixTree10Fix2
    sixTree10Combo2 sixTree10Slots sixTree10Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree10Node2

end UnionClosedBoundary.FiniteMask
