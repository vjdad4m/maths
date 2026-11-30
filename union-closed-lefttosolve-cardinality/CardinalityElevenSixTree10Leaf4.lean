import CardinalityElevenSixTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree10Combo4 : ShapeLPCombo 11 := [
  (137, .score 0), (125, .score 1), (81, .score 2), (78, .score 3), (75, .score 4),
  (205, .score 6), (125, .score 7), (175, .score 10), (1929, .union 67 13), (506, .union 67 22),
  (346, .union 67 23), (1794, .union 67 28), (549, .union 67 31), (136, .union 81 77), (198, .union 84 14),
  (810, .union 88 67), (195, .union 92 85), (259, .union 133 67), (542, .union 133 73), (797, .union 133 81),
  (1142, .union 134 67), (541, .union 134 74), (789, .union 135 30), (1359, .union 137 67), (266, .union 137 84),
  (149, .union 138 81), (331, .union 138 88), (230, .union 139 89), (517, .union 139 92), (1676, .union 140 67),
  (339, .union 140 69), (126, .union 141 83), (661, .union 141 90), (1079, .union 142 67), (245, .union 142 84),
  (490, .union 145 67), (831, .union 145 76), (322, .union 145 89), (840, .union 146 67), (55, .union 146 73),
  (376, .union 146 76), (456, .union 146 84), (79, .union 147 15), (102, .union 147 75), (1834, .union 148 67),
  (198, .union 148 88), (608, .union 149 74), (198, .union 150 11), (886, .union 150 67), (263, .union 150 82),
  (1123, .union 152 70), (1381, .union 154 67), (1773, .union 156 67), (489, .union 193 25), (346, .union 194 26),
  (206, .union 196 14), (68, .union 197 30), (325, .union 200 21), (48, .union 201 29), (204, .union 204 22),
  (636, .union 208 29), (55, .union 209 21), (93, .union 210 11), (626, .union 212 11), (661, .union 216 67),
  (65, .union 224 14), (736, .union 224 25), (891, .union 224 26), (488, .union 225 21), (312, .union 225 25),
  (909, .union 226 14), (1301, .union 228 67), (340, .union 229 67), (105, .union 230 67), (1335, .union 232 67),
  (14, .union 233 67), (147, .union 234 67), (626, .union 236 67), (1358, .union 240 67), (43, .union 241 67),
  (176, .union 242 67), (654, .union 244 67), (696, .union 248 67), (465, .union 1027 30), (389, .union 1027 67),
  (91, .union 1027 152), (549, .union 1029 11), (520, .union 1029 19), (180, .union 1029 67), (1334, .union 1030 67),
  (339, .union 1031 92), (1276, .union 1033 67), (451, .union 1034 21), (32, .union 1034 25), (633, .union 1034 67),
  (245, .union 1034 193), (303, .union 1035 19), (71, .union 1035 209), (1665, .union 1036 67), (765, .union 1037 67),
  (874, .union 1038 67), (401, .union 1041 14), (846, .union 1041 67), (47, .union 1041 69), (1033, .union 1042 67),
  (345, .union 1042 152), (397, .union 1043 28), (1683, .union 1044 67), (789, .union 1045 67), (898, .union 1046 67),
  (1710, .union 1048 67), (823, .union 1049 67), (144, .union 1050 11), (788, .union 1050 67), (1323, .union 1052 67),
  (384, .union 1089 67), (469, .union 1090 26), (198, .union 1092 25), (437, .union 1092 67), (139, .union 1092 152),
  (99, .union 1096 7), (701, .union 1096 22), (353, .union 1104 26), (465, .union 1104 69), (944, .union 1153 67),
  (1029, .union 1154 67), (1334, .union 1156 67), (339, .union 1157 67), (449, .union 1158 67), (1360, .union 1160 67),
  (374, .union 1161 67), (483, .union 1162 67), (874, .union 1164 67), (1379, .union 1168 67), (397, .union 1169 67),
  (506, .union 1170 67), (932, .union 1176 7), (14, .union 1216 7), (455, .union 1216 67), (460, .union 1248 67),
  (1124, .union 1792 67), (472, .union 1792 194), (615, .union 1792 196), (566, .union 1792 200), (467, .union 1793 73),
  (358, .union 1793 77), (308, .union 1793 84), (322, .union 1793 85), (302, .union 1793 196), (438, .union 1793 1172),
  (209, .union 1794 22), (626, .union 1794 86), (1272, .union 1794 153), (54, .union 1794 201), (142, .union 1794 210),
  (171, .union 1795 14), (362, .union 1795 152), (70, .union 1795 155), (399, .union 1795 204), (196, .union 1795 1172),
  (10, .union 1796 29), (2686, .union 1796 67), (1003, .union 1797 27), (238, .union 1797 95), (259, .union 1797 200),
  (177, .union 1797 1108), (759, .union 1798 15), (891, .union 1798 23), (160, .union 1798 88), (155, .union 1799 67),
  (113, .union 1799 158), (2730, .union 1800 67), (820, .union 1801 19), (412, .union 1801 22), (172, .union 1801 28),
  (68, .union 1801 71), (247, .union 1801 76), (629, .union 1802 21), (187, .union 1802 69), (905, .union 1802 82),
  (131, .union 1802 202), (54, .union 1803 67), (263, .union 1803 1172), (2331, .union 1804 67), (883, .union 1805 67),
  (1041, .union 1806 67), (603, .union 1808 78), (1049, .union 1808 79), (569, .union 1808 158), (532, .union 1808 208),
  (15, .union 1809 11), (439, .union 1809 67), (1294, .union 1809 131), (1332, .union 1810 67), (549, .union 1810 157),
  (351, .union 1811 15), (2359, .union 1812 67), (917, .union 1813 67), (1284, .union 1814 67), (2401, .union 1816 67),
  (966, .union 1817 67), (1124, .union 1818 67), (1689, .union 1820 67), (525, .union 1856 138), (428, .union 1856 141),
  (630, .union 1856 149), (104, .union 1857 25), (214, .union 1857 67), (451, .union 1858 30), (264, .union 1860 27),
  (665, .union 1860 147), (94, .union 1864 7), (64, .union 1864 14), (104, .union 1864 25), (4, .union 1864 27),
  (705, .union 1864 138), (26, .union 1872 15), (974, .union 1872 67), (460, .union 1920 7), (1844, .union 1920 67),
  (1198, .union 1921 67), (970, .union 1922 29), (75, .union 1922 139), (29, .union 1922 151), (177, .union 1922 198),
  (80, .union 1922 202), (1810, .union 1924 67), (1852, .union 1928 67), (1881, .union 1936 67), (509, .union 1938 67),
  (451, .union 1984 67), (442, .union 2016 67), (11000, .known 2047), (7124, .known 2046), (7379, .known 2045),
  (8292, .known 2043), (8372, .known 2039), (8427, .known 2031), (10000, .known 2015), (88279, .fixed 67 true)]

def sixTree10Node4 : ShapeUnsat 11 sixTree10Shape sixTree10Fix4 :=
  .leaf sixTree10Combo4 (lpPass_from_elevenFast sixTree10Shape (shapeKnown 11 sixTree10Shape) sixTree10Fix4
    sixTree10Combo4 sixTree10Slots sixTree10Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree10Node4

end UnionClosedBoundary.FiniteMask
