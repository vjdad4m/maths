import CardinalityElevenEightTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree0Combo4 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (9, .score 6), (9, .score 7), (28, .score 10), (107, .union 79 55),
  (106, .union 143 62), (1, .union 143 94), (107, .union 151 91), (10, .union 199 171), (103, .union 203 167),
  (4, .union 203 186), (30, .union 205 171), (77, .union 205 179), (30, .union 206 179), (39, .union 206 181),
  (26, .union 211 171), (81, .union 211 182), (25, .union 214 171), (76, .union 214 185), (74, .union 217 174),
  (7, .union 217 186), (67, .union 220 181), (24, .union 220 182), (1, .union 220 188), (45, .union 229 188),
  (19, .union 230 186), (26, .union 230 188), (1, .union 230 206), (105, .union 234 155), (1, .union 234 186),
  (2, .union 242 155), (62, .union 242 229), (1, .union 242 230), (30, .union 244 185), (75, .union 244 186),
  (4, .union 1031 213), (4, .union 1035 122), (4, .union 1037 242), (4, .union 1038 117), (1, .union 1043 182),
  (4, .union 1045 117), (4, .union 1046 117), (4, .union 1050 217), (4, .union 1059 233), (4, .union 1061 117),
  (4, .union 1065 199), (4, .union 1066 167), (4, .union 1068 236), (4, .union 1073 171), (4, .union 1074 158),
  (4, .union 1091 158), (4, .union 1094 233), (4, .union 1097 171), (1, .union 1100 236), (4, .union 1105 117),
  (4, .union 1112 233), (4, .union 1122 1043), (4, .union 1124 171), (4, .union 1128 236), (4, .union 1157 214),
  (4, .union 1161 118), (4, .union 1164 117), (4, .union 1176 122), (4, .union 1185 158), (4, .union 1188 115),
  (4, .union 1200 242), (4, .union 1218 117), (4, .union 1224 171), (4, .union 1232 109), (4, .union 1248 217),
  (107, .union 1793 157), (4, .union 1793 1121), (11, .union 1794 109), (107, .union 1794 121), (28, .union 1794 241),
  (4, .union 1794 1158), (4, .union 1794 1186), (61, .union 1795 118), (33, .union 1795 242), (92, .union 1796 173),
  (66, .union 1796 241), (93, .union 1797 124), (92, .union 1798 107), (107, .union 1800 31), (14, .union 1800 173),
  (4, .union 1800 1062), (4, .union 1800 1162), (4, .union 1800 1220), (73, .union 1801 218), (4, .union 1801 1155),
  (14, .union 1802 107), (66, .union 1802 233), (4, .union 1802 1052), (4, .union 1802 1093), (4, .union 1802 1106),
  (92, .union 1804 109), (23, .union 1808 61), (33, .union 1808 218), (94, .union 1808 236), (12, .union 1808 241),
  (4, .union 1808 1170), (93, .union 1809 227), (83, .union 1810 61), (4, .union 1810 1049), (4, .union 1810 1169),
  (92, .union 1812 213), (63, .union 1816 248), (4, .union 1816 1076), (4, .union 1816 1098), (103, .union 1824 115),
  (4, .union 1824 1108), (4, .union 1824 1136), (4, .union 1825 236), (4, .union 1825 1172), (29, .union 1826 233),
  (42, .union 1826 248), (22, .union 1826 1816), (92, .union 1828 158), (13, .union 1832 227), (92, .union 1840 110),
  (63, .union 1856 87), (14, .union 1856 103), (10, .union 1856 213), (59, .union 1856 230), (4, .union 1856 1080),
  (16, .union 1856 1801), (93, .union 1857 93), (13, .union 1858 93), (62, .union 1858 94), (17, .union 1858 1800),
  (35, .union 1860 206), (16, .union 1860 1793), (10, .union 1860 1824), (31, .union 1860 1825), (92, .union 1864 103),
  (13, .union 1872 122), (79, .union 1872 1832), (24, .union 1888 122), (31, .union 1888 174), (18, .union 1888 217),
  (12, .union 1888 220), (7, .union 1888 1796), (107, .union 1920 47), (43, .union 1920 94), (13, .union 1920 110),
  (3, .union 1920 1100), (78, .union 1921 117), (15, .union 1921 1824), (34, .union 1922 188), (4, .union 1922 1192),
  (16, .union 1922 1793), (13, .union 1922 1824), (26, .union 1922 1825), (40, .union 1924 118), (1, .union 1924 158),
  (1, .union 1924 220), (4, .union 1924 1217), (16, .union 1924 1793), (13, .union 1924 1794), (17, .union 1924 1824),
  (92, .union 1928 199), (75, .union 1936 59), (17, .union 1936 1800), (31, .union 1952 59), (60, .union 1952 122),
  (1, .union 1952 1825), (44, .union 1984 87), (12, .union 1984 124), (8, .union 1984 1793), (28, .union 1984 1825),
  (1100, .known 2047), (813, .known 2046), (811, .known 2045), (811, .known 2043), (811, .known 2039),
  (811, .known 2031), (811, .known 2015), (811, .known 1983), (811, .known 1919), (212, .fixed 7 false),
  (212, .fixed 11 false), (212, .fixed 13 false), (211, .fixed 14 false), (212, .fixed 19 false), (212, .fixed 21 false),
  (211, .fixed 22 false), (212, .fixed 25 false), (211, .fixed 26 false), (211, .fixed 28 false), (212, .fixed 35 false),
  (212, .fixed 37 false), (211, .fixed 38 false), (212, .fixed 41 false), (211, .fixed 42 false), (211, .fixed 44 false),
  (212, .fixed 49 false), (211, .fixed 50 false), (211, .fixed 52 false), (211, .fixed 56 false), (212, .fixed 67 false),
  (212, .fixed 69 false), (211, .fixed 70 false), (212, .fixed 73 false), (211, .fixed 74 false), (211, .fixed 76 false),
  (212, .fixed 81 false), (211, .fixed 82 false), (211, .fixed 84 false), (211, .fixed 88 false), (212, .fixed 97 false),
  (211, .fixed 98 false), (211, .fixed 100 false), (211, .fixed 104 false), (211, .fixed 112 false), (212, .fixed 131 false),
  (212, .fixed 133 false), (211, .fixed 134 false), (212, .fixed 137 false), (211, .fixed 138 false), (211, .fixed 140 false),
  (212, .fixed 145 false), (211, .fixed 146 false), (211, .fixed 148 false), (211, .fixed 152 false), (212, .fixed 161 false),
  (211, .fixed 162 false), (211, .fixed 164 false), (211, .fixed 168 false), (211, .fixed 176 false), (212, .fixed 193 false),
  (211, .fixed 194 false), (211, .fixed 196 false), (211, .fixed 200 false), (211, .fixed 208 false), (211, .fixed 224 false),
  (78, .fixed 1027 false), (78, .fixed 1029 false), (77, .fixed 1030 false), (78, .fixed 1033 false), (77, .fixed 1034 false),
  (77, .fixed 1036 false), (78, .fixed 1041 false), (77, .fixed 1042 false), (77, .fixed 1044 false), (77, .fixed 1048 false),
  (78, .fixed 1057 false), (77, .fixed 1058 false), (77, .fixed 1060 false), (77, .fixed 1064 false), (77, .fixed 1072 false),
  (78, .fixed 1089 false), (77, .fixed 1090 false), (77, .fixed 1092 false), (77, .fixed 1096 false), (77, .fixed 1104 false),
  (77, .fixed 1120 false), (78, .fixed 1153 false), (77, .fixed 1154 false), (77, .fixed 1156 false), (77, .fixed 1160 false),
  (77, .fixed 1168 false), (77, .fixed 1184 false), (77, .fixed 1216 false), (203, .fixed 1792 false), (177, .fixed 15 false),
  (177, .fixed 23 false), (177, .fixed 27 false), (177, .fixed 29 false), (176, .fixed 30 false), (177, .fixed 39 false),
  (177, .fixed 43 false), (177, .fixed 45 false), (176, .fixed 46 false), (177, .fixed 51 false), (177, .fixed 53 false),
  (176, .fixed 54 false), (177, .fixed 57 false), (176, .fixed 58 false), (176, .fixed 60 false), (177, .fixed 71 false),
  (177, .fixed 75 false), (177, .fixed 77 false), (176, .fixed 78 false), (177, .fixed 83 false), (177, .fixed 85 false),
  (176, .fixed 86 false), (177, .fixed 89 false), (176, .fixed 90 false), (176, .fixed 92 false), (177, .fixed 99 false),
  (177, .fixed 101 false), (176, .fixed 102 false), (177, .fixed 105 false), (176, .fixed 106 false), (176, .fixed 108 false),
  (177, .fixed 113 false), (176, .fixed 114 false), (176, .fixed 116 false), (176, .fixed 120 false), (177, .fixed 135 false),
  (177, .fixed 139 false), (177, .fixed 141 false), (176, .fixed 142 false), (177, .fixed 147 false), (177, .fixed 149 false),
  (176, .fixed 150 false), (177, .fixed 153 false), (176, .fixed 154 false), (176, .fixed 156 false), (177, .fixed 163 false),
  (177, .fixed 165 false), (176, .fixed 166 false), (177, .fixed 169 false), (176, .fixed 170 false), (176, .fixed 172 false),
  (177, .fixed 177 false), (176, .fixed 178 false), (176, .fixed 180 false), (176, .fixed 184 false), (177, .fixed 195 false),
  (177, .fixed 197 false), (176, .fixed 198 false), (177, .fixed 201 false), (176, .fixed 202 false), (176, .fixed 204 false),
  (177, .fixed 209 false), (176, .fixed 210 false), (176, .fixed 212 false), (176, .fixed 216 false), (177, .fixed 225 false),
  (176, .fixed 226 false), (176, .fixed 228 false), (176, .fixed 232 false), (176, .fixed 240 false)]

def eightTree0Node4 : ShapeUnsat 11 eightTree0Shape eightTree0Fix4 :=
  .leaf eightTree0Combo4 (lpPass_from_elevenFast eightTree0Shape (shapeKnown 11 eightTree0Shape) eightTree0Fix4
    eightTree0Combo4 eightTree0Slots eightTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree0Node4

end UnionClosedBoundary.FiniteMask
