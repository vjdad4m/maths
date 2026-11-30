import CardinalityElevenEightTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree0Combo7 : ShapeLPCombo 11 := [
  (17, .score 0), (17, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (6, .score 6), (5, .score 7), (30, .score 10), (6, .union 116 60),
  (24, .union 120 92), (13, .union 141 78), (1, .union 142 121), (73, .union 142 125), (30, .union 143 126),
  (43, .union 149 126), (47, .union 150 85), (5, .union 150 105), (3, .union 151 93), (21, .union 151 116),
  (45, .union 198 169), (51, .union 206 181), (45, .union 214 177), (9, .union 214 181), (1, .union 217 182),
  (56, .union 217 186), (27, .union 227 209), (13, .union 230 155), (31, .union 230 205), (19, .union 233 198),
  (38, .union 233 230), (27, .union 234 173), (2, .union 234 209), (23, .union 240 211), (32, .union 241 158),
  (28, .union 242 213), (80, .union 1027 15), (80, .union 1027 23), (80, .union 1027 27), (176, .union 1027 29),
  (141, .union 1027 30), (4, .union 1027 31), (80, .union 1027 39), (80, .union 1027 43), (176, .union 1027 45),
  (176, .union 1027 46), (17, .union 1027 47), (80, .union 1027 51), (120, .union 1027 53), (176, .union 1027 54),
  (17, .union 1027 55), (176, .union 1027 57), (141, .union 1027 58), (17, .union 1027 59), (266, .union 1027 60),
  (134, .union 1027 61), (134, .union 1027 62), (84, .union 1027 71), (84, .union 1027 75), (180, .union 1027 77),
  (167, .union 1027 78), (22, .union 1027 79), (84, .union 1027 83), (133, .union 1027 85), (180, .union 1027 86),
  (22, .union 1027 87), (180, .union 1027 89), (167, .union 1027 90), (22, .union 1027 91), (252, .union 1027 92),
  (137, .union 1027 93), (139, .union 1027 94), (84, .union 1027 99), (101, .union 1027 101), (180, .union 1027 102),
  (22, .union 1027 103), (167, .union 1027 105), (180, .union 1027 106), (22, .union 1027 107), (276, .union 1027 108),
  (113, .union 1027 109), (139, .union 1027 110), (101, .union 1027 113), (180, .union 1027 114), (22, .union 1027 115),
  (250, .union 1027 116), (139, .union 1027 117), (139, .union 1027 118), (252, .union 1027 120), (137, .union 1027 121),
  (139, .union 1027 122), (286, .union 1027 124), (91, .union 1027 135), (91, .union 1027 139), (173, .union 1027 141),
  (113, .union 1027 142), (91, .union 1027 147), (144, .union 1027 149), (135, .union 1027 150), (7, .union 1027 151),
  (155, .union 1027 153), (187, .union 1027 154), (17, .union 1027 155), (253, .union 1027 156), (148, .union 1027 157),
  (116, .union 1027 158), (91, .union 1027 163), (187, .union 1027 165), (142, .union 1027 166), (30, .union 1027 167),
  (142, .union 1027 169), (187, .union 1027 170), (30, .union 1027 171), (283, .union 1027 172), (86, .union 1027 173),
  (148, .union 1027 174), (142, .union 1027 177), (187, .union 1027 178), (30, .union 1027 179), (283, .union 1027 180),
  (87, .union 1027 181), (147, .union 1027 182), (283, .union 1027 184), (134, .union 1027 185), (91, .union 1027 186),
  (265, .union 1027 188), (83, .union 1027 189), (83, .union 1027 190), (95, .union 1027 195), (191, .union 1027 197),
  (127, .union 1027 198), (35, .union 1027 199), (127, .union 1027 201), (191, .union 1027 202), (35, .union 1027 203),
  (287, .union 1027 204), (122, .union 1027 205), (101, .union 1027 206), (162, .union 1027 209), (191, .union 1027 210),
  (287, .union 1027 212), (125, .union 1027 213), (98, .union 1027 214), (287, .union 1027 216), (95, .union 1027 217),
  (128, .union 1027 218), (270, .union 1027 220), (89, .union 1027 221), (89, .union 1027 222), (85, .union 1027 225),
  (191, .union 1027 226), (9, .union 1027 227), (287, .union 1027 228), (153, .union 1027 229), (70, .union 1027 230),
  (287, .union 1027 232), (86, .union 1027 233), (124, .union 1027 234), (270, .union 1027 236), (89, .union 1027 237),
  (89, .union 1027 238), (264, .union 1027 240), (121, .union 1027 241), (125, .union 1027 242), (270, .union 1027 244),
  (89, .union 1027 245), (89, .union 1027 246), (270, .union 1027 248), (89, .union 1027 249), (89, .union 1027 250),
  (228, .union 1027 252), (29, .union 1029 1027), (29, .union 1030 1027), (29, .union 1033 1027), (29, .union 1034 1027),
  (104, .union 1036 1027), (29, .union 1041 1027), (29, .union 1042 1027), (104, .union 1044 1027), (104, .union 1048 1027),
  (8, .union 1052 218), (54, .union 1052 1027), (29, .union 1057 1027), (29, .union 1058 1027), (104, .union 1060 1027),
  (104, .union 1064 1027), (6, .union 1068 1027), (104, .union 1072 1027), (62, .union 1076 1027), (21, .union 1080 225),
  (41, .union 1080 1027), (32, .union 1089 1027), (32, .union 1090 1027), (107, .union 1092 1027), (107, .union 1096 1027),
  (2, .union 1100 121), (30, .union 1100 156), (35, .union 1100 173), (107, .union 1104 1027), (33, .union 1108 101),
  (33, .union 1108 1027), (56, .union 1112 53), (10, .union 1112 233), (107, .union 1120 1027), (66, .union 1124 1027),
  (66, .union 1128 225), (66, .union 1136 1027), (37, .union 1153 1027), (37, .union 1154 1027), (112, .union 1156 1027),
  (112, .union 1160 1027), (73, .union 1164 1027), (112, .union 1168 1027), (73, .union 1172 1027), (17, .union 1176 218),
  (56, .union 1176 1068), (112, .union 1184 1027), (9, .union 1188 105), (64, .union 1188 201), (27, .union 1192 109),
  (8, .union 1208 1027), (115, .union 1216 1027), (23, .union 1220 1192), (8, .union 1220 1196), (32, .union 1224 153),
  (45, .union 1224 166), (30, .union 1232 58), (47, .union 1232 101), (69, .union 1248 1027), (8, .union 1248 1204),
  (13, .union 1252 31), (13, .union 1256 1027), (13, .union 1264 185), (80, .union 1792 113), (12, .union 1792 211),
  (100, .union 1792 1027), (35, .union 1793 30), (45, .union 1793 1220), (7, .union 1794 225), (73, .union 1794 1200),
  (176, .union 1796 1027), (17, .union 1797 1027), (17, .union 1798 1027), (176, .union 1800 1027), (17, .union 1801 1027),
  (17, .union 1802 1027), (134, .union 1804 1027), (176, .union 1808 1027), (17, .union 1809 1027), (17, .union 1810 1027),
  (134, .union 1812 1027), (134, .union 1816 1027), (67, .union 1820 1027), (176, .union 1824 1027), (17, .union 1825 1027),
  (17, .union 1826 1027), (134, .union 1828 1027), (134, .union 1832 1027), (67, .union 1836 1027), (134, .union 1840 1027),
  (67, .union 1844 1027), (67, .union 1848 1027), (173, .union 1856 1027), (8, .union 1856 1180), (22, .union 1857 1027),
  (9, .union 1858 1027), (13, .union 1858 1228), (139, .union 1860 1027), (139, .union 1864 1027), (73, .union 1868 1027),
  (139, .union 1872 1027), (73, .union 1876 1027), (73, .union 1880 1027), (139, .union 1888 1027), (73, .union 1892 1027),
  (73, .union 1896 1027), (73, .union 1904 1027), (187, .union 1920 1027), (7, .union 1921 1027), (23, .union 1921 1192),
  (5, .union 1922 58), (13, .union 1922 90), (12, .union 1922 225), (148, .union 1924 1027), (148, .union 1928 1027),
  (83, .union 1932 1027), (148, .union 1936 1027), (83, .union 1940 1027), (83, .union 1944 1027), (148, .union 1952 1027),
  (83, .union 1956 1027), (83, .union 1960 1027), (83, .union 1968 1027), (153, .union 1984 1027), (89, .union 1988 1027),
  (89, .union 1992 1027), (89, .union 2000 1027), (89, .union 2016 1027), (1100, .known 2047), (643, .known 2046),
  (643, .known 2045), (867, .known 2043), (867, .known 2039), (867, .known 2031), (867, .known 2015),
  (877, .known 1983), (892, .known 1919), (118, .fixed 7 false), (118, .fixed 11 false), (192, .fixed 13 false),
  (192, .fixed 14 false), (118, .fixed 19 false), (192, .fixed 21 false), (192, .fixed 22 false), (192, .fixed 25 false),
  (192, .fixed 26 false), (267, .fixed 28 false), (118, .fixed 35 false), (192, .fixed 37 false), (192, .fixed 38 false),
  (192, .fixed 41 false), (192, .fixed 42 false), (267, .fixed 44 false), (192, .fixed 49 false), (192, .fixed 50 false),
  (267, .fixed 52 false), (267, .fixed 56 false), (121, .fixed 67 false), (196, .fixed 69 false), (196, .fixed 70 false),
  (196, .fixed 73 false), (196, .fixed 74 false), (270, .fixed 76 false), (196, .fixed 81 false), (196, .fixed 82 false),
  (270, .fixed 84 false), (270, .fixed 88 false), (196, .fixed 97 false), (196, .fixed 98 false), (270, .fixed 100 false),
  (270, .fixed 104 false), (270, .fixed 112 false), (126, .fixed 131 false), (201, .fixed 133 false), (201, .fixed 134 false),
  (201, .fixed 137 false), (201, .fixed 138 false), (275, .fixed 140 false), (201, .fixed 145 false), (201, .fixed 146 false),
  (275, .fixed 148 false), (275, .fixed 152 false), (201, .fixed 161 false), (201, .fixed 162 false), (275, .fixed 164 false),
  (275, .fixed 168 false), (275, .fixed 176 false), (204, .fixed 193 false), (204, .fixed 194 false), (279, .fixed 196 false),
  (279, .fixed 200 false), (279, .fixed 208 false), (279, .fixed 224 false), (26103, .fixed 1027 true)]

def eightTree0Node7 : ShapeUnsat 11 eightTree0Shape eightTree0Fix7 :=
  .leaf eightTree0Combo7 (lpPass_from_elevenFast eightTree0Shape (shapeKnown 11 eightTree0Shape) eightTree0Fix7
    eightTree0Combo7 eightTree0Slots eightTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree0Node7

end UnionClosedBoundary.FiniteMask
