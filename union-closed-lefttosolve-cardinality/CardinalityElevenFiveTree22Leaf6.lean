import CardinalityElevenFiveTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree22Combo6 : ShapeLPCombo 11 := [
  (16, .score 0), (16, .score 1), (7, .score 2), (7, .score 3), (22, .score 5),
  (8, .score 6), (8, .score 7), (15, .score 10), (39, .union 35 13), (114, .union 35 14),
  (149, .union 69 35), (22, .union 70 46), (182, .union 73 35), (208, .union 76 35), (88, .union 78 35),
  (65, .union 97 35), (35, .union 100 13), (18, .union 102 35), (34, .union 104 78), (13, .union 105 76),
  (9, .union 106 100), (18, .union 108 101), (28, .union 133 78), (42, .union 133 100), (103, .union 134 104),
  (9, .union 137 74), (22, .union 137 76), (127, .union 138 35), (55, .union 138 98), (39, .union 139 35),
  (235, .union 140 35), (2, .union 140 45), (1, .union 141 108), (60, .union 142 35), (25, .union 142 67),
  (51, .union 142 100), (33, .union 161 69), (65, .union 162 35), (9, .union 162 140), (134, .union 164 35),
  (3, .union 164 42), (14, .union 165 35), (3, .union 165 76), (18, .union 166 35), (18, .union 169 141),
  (18, .union 170 70), (54, .union 172 14), (46, .union 172 141), (22, .union 193 14), (79, .union 193 41),
  (9, .union 194 7), (130, .union 194 35), (18, .union 194 168), (12, .union 195 15), (238, .union 196 35),
  (22, .union 197 11), (4, .union 197 161), (120, .union 197 168), (238, .union 200 35), (74, .union 202 35),
  (229, .union 204 35), (114, .union 205 35), (92, .union 206 35), (50, .union 224 35), (79, .union 224 134),
  (7, .union 226 202), (15, .union 228 11), (74, .union 228 35), (68, .union 232 13), (21, .union 232 142),
  (22, .union 236 35), (151, .union 240 35), (98, .union 244 35), (98, .union 248 35), (16, .union 252 35),
  (68, .union 1027 35), (132, .union 1029 35), (3, .union 1030 37), (6, .union 1030 45), (87, .union 1030 131),
  (36, .union 1030 139), (11, .union 1031 35), (132, .union 1033 35), (74, .union 1034 15), (58, .union 1034 135),
  (11, .union 1035 35), (196, .union 1036 35), (93, .union 1037 35), (93, .union 1038 35), (23, .union 1057 35),
  (23, .union 1058 35), (88, .union 1060 35), (88, .union 1064 35), (36, .union 1068 37), (124, .union 1089 35),
  (124, .union 1090 35), (188, .union 1092 35), (82, .union 1093 35), (82, .union 1094 35), (188, .union 1096 35),
  (82, .union 1097 35), (82, .union 1098 35), (165, .union 1100 35), (27, .union 1120 7), (27, .union 1120 11),
  (11, .union 1120 35), (6, .union 1120 74), (9, .union 1120 194), (25, .union 1124 35), (25, .union 1128 35),
  (124, .union 1153 35), (55, .union 1154 35), (68, .union 1154 67), (188, .union 1156 35), (82, .union 1157 35),
  (82, .union 1158 35), (188, .union 1160 35), (82, .union 1161 35), (82, .union 1162 35), (165, .union 1164 35),
  (79, .union 1184 35), (52, .union 1188 35), (25, .union 1192 35), (179, .union 1216 35), (71, .union 1217 35),
  (71, .union 1218 35), (154, .union 1220 35), (154, .union 1224 35), (101, .union 1228 35), (208, .union 1792 35),
  (20, .union 1792 37), (65, .union 1792 74), (146, .union 1793 44), (21, .union 1793 45), (17, .union 1793 135),
  (4, .union 1793 143), (30, .union 1793 198), (79, .union 1794 42), (139, .union 1794 77), (6, .union 1795 11),
  (72, .union 1795 193), (56, .union 1796 11), (82, .union 1796 38), (8, .union 1796 131), (18, .union 1796 198),
  (70, .union 1796 201), (66, .union 1796 202), (179, .union 1797 35), (127, .union 1798 35), (52, .union 1798 195),
  (282, .union 1800 35), (19, .union 1800 98), (63, .union 1801 7), (2, .union 1801 105), (16, .union 1801 107),
  (98, .union 1801 198), (75, .union 1802 71), (4, .union 1802 74), (8, .union 1802 106), (92, .union 1802 141),
  (280, .union 1804 35), (112, .union 1805 35), (112, .union 1806 35), (3, .union 1824 41), (7, .union 1824 78),
  (151, .union 1824 137), (5, .union 1825 70), (3, .union 1825 105), (8, .union 1826 194), (48, .union 1828 13),
  (46, .union 1828 35), (15, .union 1828 77), (70, .union 1832 35), (39, .union 1832 74), (19, .union 1836 35),
  (7, .union 1836 46), (3, .union 1836 67), (2, .union 1836 133), (168, .union 1856 35), (22, .union 1856 67),
  (81, .union 1856 108), (18, .union 1856 133), (137, .union 1857 70), (20, .union 1857 75), (9, .union 1857 97),
  (166, .union 1858 35), (266, .union 1860 35), (97, .union 1861 35), (97, .union 1862 35), (266, .union 1864 35),
  (97, .union 1865 35), (165, .union 1866 35), (216, .union 1868 35), (2, .union 1888 7), (36, .union 1888 35),
  (58, .union 1888 201), (227, .union 1920 35), (4, .union 1920 79), (22, .union 1920 131), (36, .union 1920 161),
  (26, .union 1921 7), (60, .union 1921 74), (55, .union 1921 75), (18, .union 1921 201), (7, .union 1921 225),
  (143, .union 1922 35), (23, .union 1922 37), (266, .union 1924 35), (97, .union 1925 35), (97, .union 1926 35),
  (266, .union 1928 35), (97, .union 1929 35), (97, .union 1930 35), (216, .union 1932 35), (3, .union 1952 77),
  (93, .union 1952 133), (14, .union 1956 35), (14, .union 1960 35), (253, .union 1984 35), (81, .union 1985 35),
  (81, .union 1986 35), (200, .union 1988 35), (200, .union 1992 35), (1100, .known 2047), (662, .known 2046),
  (662, .known 2045), (855, .known 2043), (855, .known 2039), (1000, .known 2031), (12587, .fixed 35 true)]

def fiveTree22Node6 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix6 :=
  .leaf fiveTree22Combo6 (lpPass_from_binaryGeneric fiveTree22Shape (shapeKnown 11 fiveTree22Shape) fiveTree22Fix6
    fiveTree22Combo6 fiveTree22Slots fiveTree22Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree22Node6

end UnionClosedBoundary.FiniteMask
