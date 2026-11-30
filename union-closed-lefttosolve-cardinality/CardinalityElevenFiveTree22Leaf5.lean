import CardinalityElevenFiveTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree22Combo5 : ShapeLPCombo 11 := [
  (13, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (19, .score 5),
  (20, .score 6), (8, .score 7), (19, .score 10), (123, .union 97 7), (123, .union 97 13),
  (157, .union 97 14), (63, .union 97 15), (85, .union 97 39), (34, .union 97 43), (78, .union 97 46),
  (16, .union 97 47), (81, .union 97 71), (85, .union 97 75), (16, .union 98 46), (43, .union 100 46),
  (185, .union 135 97), (48, .union 139 77), (140, .union 139 97), (185, .union 141 97), (237, .union 142 97),
  (94, .union 161 14), (4, .union 161 111), (9, .union 162 78), (118, .union 162 97), (34, .union 162 104),
  (12, .union 163 97), (67, .union 163 111), (59, .union 164 97), (12, .union 164 98), (47, .union 164 104),
  (18, .union 164 106), (24, .union 164 108), (75, .union 165 97), (69, .union 166 97), (35, .union 166 100),
  (24, .union 166 102), (4, .union 167 97), (97, .union 168 78), (51, .union 168 97), (13, .union 168 98),
  (79, .union 169 97), (113, .union 170 97), (18, .union 170 98), (28, .union 172 78), (69, .union 172 97),
  (22, .union 172 98), (9, .union 172 106), (4, .union 173 97), (68, .union 174 97), (51, .union 193 15),
  (33, .union 202 103), (25, .union 240 11), (55, .union 240 43), (10, .union 242 200), (6, .union 244 97),
  (10, .union 248 97), (127, .union 1027 97), (124, .union 1029 97), (36, .union 1030 103), (4, .union 1030 203),
  (124, .union 1030 204), (82, .union 1031 97), (127, .union 1033 97), (85, .union 1034 45), (56, .union 1034 103),
  (9, .union 1034 171), (18, .union 1034 232), (86, .union 1035 97), (164, .union 1036 97), (82, .union 1037 97),
  (135, .union 1038 97), (41, .union 1057 103), (82, .union 1058 97), (79, .union 1060 97), (25, .union 1062 97),
  (82, .union 1064 97), (28, .union 1066 97), (25, .union 1068 15), (38, .union 1089 15), (6, .union 1090 195),
  (73, .union 1090 224), (4, .union 1092 7), (16, .union 1092 77), (57, .union 1092 97), (21, .union 1094 97),
  (32, .union 1096 11), (47, .union 1096 97), (25, .union 1098 97), (21, .union 1100 97), (119, .union 1153 97),
  (160, .union 1154 97), (76, .union 1155 97), (157, .union 1156 97), (73, .union 1157 97), (125, .union 1158 97),
  (160, .union 1160 97), (76, .union 1161 97), (129, .union 1162 97), (125, .union 1164 97), (74, .union 1184 97),
  (19, .union 1186 97), (15, .union 1188 97), (19, .union 1192 97), (72, .union 1216 97), (15, .union 1218 97),
  (12, .union 1220 97), (2, .union 1224 97), (72, .union 1792 13), (173, .union 1792 97), (5, .union 1792 196),
  (14, .union 1792 228), (72, .union 1793 197), (75, .union 1793 198), (64, .union 1793 206), (196, .union 1794 97),
  (51, .union 1794 193), (17, .union 1794 198), (170, .union 1795 97), (17, .union 1796 77), (180, .union 1796 97),
  (63, .union 1796 202), (166, .union 1797 97), (230, .union 1798 97), (97, .union 1799 97), (129, .union 1800 97),
  (16, .union 1800 193), (118, .union 1800 196), (137, .union 1801 97), (33, .union 1801 196), (234, .union 1802 97),
  (102, .union 1803 97), (230, .union 1804 97), (169, .union 1805 97), (172, .union 1806 97), (17, .union 1824 15),
  (32, .union 1824 198), (48, .union 1824 200), (39, .union 1824 201), (18, .union 1824 226), (36, .union 1825 201),
  (100, .union 1826 200), (26, .union 1828 97), (69, .union 1828 195), (100, .union 1832 97), (19, .union 1834 97),
  (14, .union 1836 97), (59, .union 1856 11), (48, .union 1856 97), (43, .union 1856 143), (32, .union 1857 202),
  (84, .union 1858 7), (12, .union 1858 79), (91, .union 1860 11), (96, .union 1864 143), (14, .union 1866 1224),
  (254, .union 1920 97), (5, .union 1921 11), (16, .union 1921 13), (44, .union 1921 97), (23, .union 1921 161),
  (70, .union 1921 194), (223, .union 1922 97), (88, .union 1923 97), (218, .union 1924 97), (83, .union 1925 97),
  (159, .union 1926 97), (223, .union 1928 97), (88, .union 1929 97), (164, .union 1930 97), (159, .union 1932 97),
  (88, .union 1952 194), (84, .union 1984 97), (1100, .known 2047), (732, .known 2046), (854, .known 2045),
  (846, .known 2043), (854, .known 2039), (1000, .known 2031), (128, .fixed 35 false), (125, .fixed 37 false),
  (166, .fixed 38 false), (128, .fixed 41 false), (169, .fixed 42 false), (166, .fixed 44 false), (125, .fixed 67 false),
  (123, .fixed 69 false), (163, .fixed 70 false), (125, .fixed 73 false), (166, .fixed 74 false), (163, .fixed 76 false),
  (206, .fixed 131 false), (203, .fixed 133 false), (244, .fixed 134 false), (206, .fixed 137 false), (247, .fixed 138 false),
  (244, .fixed 140 false), (9489, .fixed 97 true)]

def fiveTree22Node5 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix5 :=
  .leaf fiveTree22Combo5 (lpPass_from_binaryGeneric fiveTree22Shape (shapeKnown 11 fiveTree22Shape) fiveTree22Fix5
    fiveTree22Combo5 fiveTree22Slots fiveTree22Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree22Node5

end UnionClosedBoundary.FiniteMask
