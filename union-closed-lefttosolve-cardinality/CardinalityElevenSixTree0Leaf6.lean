import CardinalityElevenSixTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree0Combo6 : ShapeLPCombo 11 := [
  (173, .score 0), (222, .score 1), (173, .score 2), (67, .score 3), (67, .score 4),
  (67, .score 5), (83, .score 6), (149, .score 10), (709, .union 14 7), (367, .union 19 13),
  (709, .union 21 7), (346, .union 21 11), (61, .union 21 14), (691, .union 29 7), (246, .union 30 7),
  (456, .union 41 7), (543, .union 41 26), (564, .union 42 7), (691, .union 45 7), (1858, .union 49 7),
  (221, .union 50 44), (126, .union 50 46), (335, .union 53 7), (2600, .union 56 7), (378, .union 58 7),
  (76, .union 58 28), (120, .union 60 46), (306, .union 193 52), (115, .union 193 58), (17, .union 195 7),
  (376, .union 196 26), (374, .union 196 57), (1142, .union 197 7), (2951, .union 200 7), (948, .union 201 42),
  (948, .union 202 44), (704, .union 202 52), (255, .union 204 41), (2327, .union 208 7), (246, .union 208 54),
  (71, .union 209 44), (63, .union 209 50), (524, .union 210 201), (8, .union 211 43), (694, .union 212 50),
  (2628, .union 216 7), (424, .union 216 11), (279, .union 217 7), (306, .union 217 28), (149, .union 217 51),
  (985, .union 217 60), (572, .union 218 28), (86, .union 218 52), (855, .union 220 7), (1136, .union 224 7),
  (246, .union 224 27), (8, .union 224 214), (1191, .union 225 7), (1652, .union 226 25), (51, .union 228 13),
  (2898, .union 232 7), (864, .union 233 7), (565, .union 234 220), (3052, .union 240 7), (8, .union 241 227),
  (298, .union 242 220), (877, .union 242 241), (710, .union 244 7), (517, .union 244 218), (2885, .union 248 7),
  (1073, .union 249 7), (431, .union 250 7), (1073, .union 252 7), (191, .union 1027 7), (537, .union 1029 7),
  (191, .union 1030 7), (405, .union 1033 7), (875, .union 1033 204), (934, .union 1034 7), (1280, .union 1036 7),
  (1280, .union 1041 7), (934, .union 1042 7), (405, .union 1044 7), (239, .union 1044 37), (636, .union 1044 194),
  (2022, .union 1048 7), (903, .union 1049 7), (225, .union 1050 7), (233, .union 1050 194), (903, .union 1052 7),
  (1280, .union 1057 7), (934, .union 1058 7), (405, .union 1060 7), (875, .union 1060 193), (2022, .union 1064 7),
  (903, .union 1065 7), (225, .union 1066 7), (233, .union 1066 57), (903, .union 1068 7), (2022, .union 1072 7),
  (903, .union 1073 7), (225, .union 1074 7), (233, .union 1074 224), (903, .union 1076 7), (1857, .union 1080 7),
  (259, .union 1081 7), (259, .union 1084 7), (1965, .union 1216 7), (409, .union 1216 50), (1354, .union 1217 7),
  (403, .union 1218 204), (506, .union 1218 205), (82, .union 1220 7), (767, .union 1220 209), (504, .union 1220 229),
  (2308, .union 1224 7), (810, .union 1225 7), (267, .union 1226 7), (810, .union 1228 7), (2308, .union 1232 7),
  (810, .union 1233 7), (267, .union 1234 7), (810, .union 1236 7), (1977, .union 1240 7), (2308, .union 1248 7),
  (810, .union 1249 7), (267, .union 1250 7), (810, .union 1252 7), (1977, .union 1256 7), (1977, .union 1264 7),
  (1379, .union 1272 7), (727, .union 1792 22), (298, .union 1792 37), (233, .union 1792 43), (8, .union 1792 206),
  (363, .union 1792 208), (1327, .union 1792 224), (154, .union 1793 232), (1718, .union 1793 236), (230, .union 1793 244),
  (205, .union 1794 25), (540, .union 1794 60), (912, .union 1794 193), (15, .union 1795 7), (1746, .union 1796 7),
  (356, .union 1796 53), (558, .union 1797 7), (15, .union 1798 208), (2487, .union 1800 7), (570, .union 1800 58),
  (1219, .union 1801 7), (482, .union 1801 55), (24, .union 1801 241), (618, .union 1802 44), (564, .union 1802 204),
  (46, .union 1804 7), (852, .union 1804 209), (827, .union 1804 225), (2027, .union 1808 7), (876, .union 1808 212),
  (154, .union 1808 228), (402, .union 1809 19), (761, .union 1809 52), (527, .union 1809 212), (35, .union 1809 213),
  (750, .union 1810 28), (191, .union 1810 209), (241, .union 1810 228), (1725, .union 1812 7), (2856, .union 1816 7),
  (36, .union 1816 225), (1081, .union 1817 7), (434, .union 1818 7), (6, .union 1818 43), (1081, .union 1820 7),
  (3057, .union 1824 7), (695, .union 1825 7), (769, .union 1825 35), (261, .union 1825 244), (21, .union 1826 41),
  (1038, .union 1826 57), (123, .union 1826 241), (769, .union 1828 38), (270, .union 1828 201), (686, .union 1828 241),
  (2892, .union 1832 7), (1081, .union 1833 7), (397, .union 1834 7), (42, .union 1834 225), (1081, .union 1836 7),
  (2892, .union 1840 7), (1081, .union 1841 7), (397, .union 1842 7), (42, .union 1842 22), (1081, .union 1844 7),
  (2461, .union 1848 7), (3436, .union 1984 7), (8, .union 1984 230), (864, .union 1985 7), (669, .union 1985 196),
  (201, .union 1985 201), (301, .union 1986 7), (790, .union 1986 196), (592, .union 1988 26), (624, .union 1988 207),
  (517, .union 1988 213), (3112, .union 1992 7), (1123, .union 1993 7), (923, .union 1996 7), (3475, .union 2000 7),
  (923, .union 2001 7), (1799, .union 2004 7), (154, .union 2008 28), (697, .union 2008 198), (154, .union 2008 201),
  (45, .union 2008 205), (854, .union 2008 233), (610, .union 2008 234), (4439, .union 2016 7), (923, .union 2017 7),
  (182, .union 2018 7), (923, .union 2020 7), (697, .union 2024 13), (680, .union 2024 195), (8, .union 2024 203),
  (975, .union 2024 210), (154, .union 2024 228), (578, .union 2032 37), (583, .union 2032 41), (98, .union 2032 51),
  (61, .union 2032 58), (993, .union 2032 194), (154, .union 2032 209), (47, .union 2032 229), (153, .union 2040 210),
  (1497, .union 2040 228), (11000, .known 2047), (6372, .known 2046), (5335, .known 2045), (6372, .known 2043),
  (8600, .known 2039), (8600, .known 2031), (8600, .known 2015), (136145, .fixed 7 true)]

def sixTree0Node6 : ShapeUnsat 11 sixTree0Shape sixTree0Fix6 :=
  .leaf sixTree0Combo6 (lpPass_from_elevenFast sixTree0Shape (shapeKnown 11 sixTree0Shape) sixTree0Fix6
    sixTree0Combo6 sixTree0Slots sixTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree0Node6

end UnionClosedBoundary.FiniteMask
