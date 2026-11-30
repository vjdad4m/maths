import CardinalityElevenSevenTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree4Combo8 : ShapeLPCombo 11 := [
  (177, .score 0), (177, .score 1), (177, .score 2), (50, .score 3), (50, .score 4),
  (50, .score 5), (151, .score 7), (167, .score 10), (805, .union 27 7), (143, .union 29 7),
  (184, .union 35 7), (51, .union 38 7), (949, .union 41 7), (949, .union 49 7), (2419, .union 56 7),
  (462, .union 131 7), (220, .union 133 7), (242, .union 133 56), (462, .union 134 7), (610, .union 137 7),
  (304, .union 137 19), (438, .union 137 60), (1351, .union 138 7), (99, .union 140 7), (25, .union 140 22),
  (655, .union 140 42), (89, .union 145 13), (662, .union 145 50), (27, .union 145 52), (573, .union 145 140),
  (1351, .union 146 7), (709, .union 148 7), (454, .union 148 46), (164, .union 148 50), (1475, .union 152 7),
  (637, .union 152 14), (129, .union 152 59), (785, .union 153 7), (359, .union 153 26), (917, .union 154 7),
  (357, .union 156 50), (662, .union 161 42), (1351, .union 162 7), (709, .union 164 7), (7, .union 164 46),
  (889, .union 168 7), (714, .union 168 22), (69, .union 168 37), (311, .union 168 51), (324, .union 169 21),
  (593, .union 169 44), (227, .union 169 154), (1144, .union 170 7), (1144, .union 172 7), (1742, .union 176 7),
  (499, .union 176 54), (508, .union 177 156), (635, .union 177 164), (291, .union 178 7), (1144, .union 180 7),
  (2287, .union 184 7), (736, .union 185 7), (736, .union 186 7), (736, .union 188 7), (607, .union 193 7),
  (874, .union 193 26), (40, .union 193 58), (874, .union 194 44), (140, .union 194 56), (320, .union 194 59),
  (451, .union 195 7), (187, .union 196 26), (874, .union 196 49), (459, .union 196 178), (451, .union 198 7),
  (2525, .union 200 7), (66, .union 200 37), (1344, .union 201 60), (250, .union 201 156), (686, .union 202 28),
  (801, .union 202 52), (107, .union 202 54), (499, .union 204 161), (1378, .union 208 7), (623, .union 208 13),
  (414, .union 208 38), (176, .union 208 43), (810, .union 209 58), (1148, .union 212 7), (2738, .union 216 7),
  (298, .union 217 58), (1004, .union 218 7), (236, .union 220 49), (449, .union 220 62), (1351, .union 224 7),
  (874, .union 224 11), (256, .union 224 29), (111, .union 224 38), (470, .union 225 7), (705, .union 226 7),
  (1738, .union 232 7), (836, .union 233 7), (308, .union 233 44), (143, .union 233 218), (1168, .union 234 7),
  (1873, .union 240 7), (865, .union 240 19), (335, .union 241 7), (8, .union 241 50), (248, .union 242 7),
  (479, .union 242 30), (50, .union 242 57), (1287, .union 244 7), (2684, .union 248 7), (778, .union 249 7),
  (919, .union 250 7), (778, .union 252 7), (350, .union 1027 7), (350, .union 1029 7), (350, .union 1030 7),
  (257, .union 1033 168), (889, .union 1033 236), (996, .union 1034 7), (244, .union 1034 25), (1240, .union 1036 7),
  (1240, .union 1041 7), (996, .union 1042 7), (244, .union 1042 43), (805, .union 1044 37), (204, .union 1044 44),
  (2050, .union 1048 7), (79, .union 1048 44), (1000, .union 1049 7), (335, .union 1050 7), (594, .union 1050 25),
  (71, .union 1050 45), (1000, .union 1052 232), (1240, .union 1057 7), (44, .union 1058 7), (398, .union 1058 236),
  (952, .union 1060 7), (144, .union 1060 37), (144, .union 1060 38), (1384, .union 1064 7), (295, .union 1064 11),
  (449, .union 1064 38), (838, .union 1065 45), (1000, .union 1066 7), (1000, .union 1068 7), (2129, .union 1072 7),
  (1000, .union 1073 7), (255, .union 1074 7), (555, .union 1074 63), (190, .union 1074 161), (811, .union 1076 217),
  (2144, .union 1080 7), (560, .union 1081 7), (560, .union 1082 7), (843, .union 1084 7), (533, .union 1153 7),
  (533, .union 1154 7), (533, .union 1156 7), (1422, .union 1160 7), (91, .union 1161 7), (91, .union 1162 7),
  (91, .union 1164 7), (1422, .union 1168 7), (91, .union 1169 7), (91, .union 1170 7), (91, .union 1172 7),
  (1235, .union 1176 7), (1422, .union 1184 7), (91, .union 1185 7), (91, .union 1186 7), (91, .union 1188 7),
  (1235, .union 1192 7), (1235, .union 1200 7), (847, .union 1208 7), (1773, .union 1216 7), (542, .union 1217 7),
  (542, .union 1218 7), (542, .union 1220 7), (1685, .union 1224 7), (1685, .union 1232 7), (1398, .union 1240 7),
  (1685, .union 1248 7), (1398, .union 1256 7), (1398, .union 1264 7), (910, .union 1272 7), (430, .union 1792 22),
  (430, .union 1792 30), (430, .union 1792 35), (598, .union 1792 51), (943, .union 1792 241), (430, .union 1793 21),
  (510, .union 1793 29), (138, .union 1793 50), (824, .union 1793 53), (1221, .union 1794 25), (681, .union 1794 52),
  (264, .union 1795 7), (1817, .union 1796 7), (85, .union 1796 37), (147, .union 1798 56), (117, .union 1798 60),
  (430, .union 1800 14), (298, .union 1800 50), (304, .union 1800 54), (1124, .union 1800 225), (890, .union 1800 226),
  (1568, .union 1801 7), (94, .union 1801 28), (1662, .union 1802 7), (456, .union 1808 13), (104, .union 1808 27),
  (156, .union 1808 35), (448, .union 1808 46), (393, .union 1808 178), (182, .union 1808 193), (182, .union 1808 196),
  (1124, .union 1808 228), (1662, .union 1809 7), (1568, .union 1810 7), (94, .union 1810 1076), (28, .union 1812 156),
  (1595, .union 1812 210), (39, .union 1812 220), (2661, .union 1816 7), (399, .union 1816 35), (424, .union 1817 7),
  (798, .union 1817 1058), (773, .union 1818 7), (449, .union 1818 61), (721, .union 1820 7), (237, .union 1820 58),
  (264, .union 1820 1797), (2678, .union 1824 7), (102, .union 1824 14), (85, .union 1824 53), (181, .union 1824 209),
  (741, .union 1825 42), (489, .union 1825 43), (432, .union 1825 50), (755, .union 1826 28), (549, .union 1826 52),
  (154, .union 1826 60), (94, .union 1826 1033), (553, .union 1828 7), (1109, .union 1828 41), (2392, .union 1832 7),
  (668, .union 1832 58), (1222, .union 1833 7), (1222, .union 1834 1804), (965, .union 1836 7), (162, .union 1836 1065),
  (95, .union 1836 1076), (3060, .union 1840 7), (807, .union 1841 7), (415, .union 1841 21), (1222, .union 1842 57),
  (712, .union 1844 7), (510, .union 1844 242), (2874, .union 1848 7), (582, .union 1849 7), (1547, .union 1850 7),
  (677, .union 1852 7), (2136, .union 1920 7), (551, .union 1921 7), (551, .union 1922 7), (551, .union 1924 7),
  (1949, .union 1928 7), (1949, .union 1936 7), (1561, .union 1944 7), (1949, .union 1952 7), (1561, .union 1960 7),
  (1561, .union 1968 7), (363, .union 1976 194), (140, .union 1976 218), (470, .union 1976 228), (2500, .union 1984 7),
  (560, .union 1985 7), (560, .union 1986 7), (560, .union 1988 7), (2212, .union 1992 7), (2212, .union 2000 7),
  (639, .union 2008 26), (523, .union 2008 28), (563, .union 2008 220), (2212, .union 2016 7), (6, .union 2024 194),
  (603, .union 2024 209), (447, .union 2024 212), (118, .union 2024 234), (440, .union 2024 1804), (111, .union 2024 1826),
  (451, .union 2032 197), (1095, .union 2032 204), (178, .union 2032 217), (781, .union 2040 57), (25, .union 2040 148),
  (230, .union 2040 1044), (11000, .known 2047), (6279, .known 2046), (6279, .known 2045), (6279, .known 2043),
  (8948, .known 2039), (8948, .known 2031), (8948, .known 2015), (10000, .known 1983), (155175, .fixed 7 true)]

def sevenTree4Node8 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix8 :=
  .leaf sevenTree4Combo8 (lpPass_from_elevenFast sevenTree4Shape (shapeKnown 11 sevenTree4Shape) sevenTree4Fix8
    sevenTree4Combo8 sevenTree4Slots sevenTree4Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree4Node8

end UnionClosedBoundary.FiniteMask
