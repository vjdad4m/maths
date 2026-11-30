import CardinalityElevenSevenTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree5Combo4 : ShapeLPCombo 11 := [
  (153, .score 0), (153, .score 1), (153, .score 2), (71, .score 3), (84, .score 4),
  (71, .score 5), (167, .score 7), (148, .score 8), (764, .union 30 7), (1107, .union 42 7),
  (155, .union 50 7), (609, .union 51 7), (1590, .union 57 7), (36, .union 58 7), (144, .union 59 7),
  (144, .union 62 7), (686, .union 131 49), (563, .union 133 60), (909, .union 137 19), (356, .union 137 28),
  (1265, .union 138 7), (306, .union 140 7), (113, .union 140 29), (846, .union 140 53), (45, .union 141 29),
  (103, .union 142 7), (991, .union 145 7), (182, .union 145 37), (909, .union 146 14), (827, .union 148 7),
  (176, .union 148 41), (975, .union 152 7), (776, .union 152 35), (728, .union 153 7), (728, .union 154 7),
  (728, .union 156 7), (458, .union 161 11), (128, .union 161 13), (408, .union 162 7), (88, .union 162 19),
  (634, .union 162 28), (135, .union 162 49), (1265, .union 164 7), (103, .union 165 28), (1699, .union 168 7),
  (144, .union 168 61), (103, .union 169 23), (306, .union 169 35), (846, .union 170 7), (444, .union 172 7),
  (206, .union 172 29), (131, .union 172 41), (1751, .union 176 7), (726, .union 177 52), (728, .union 178 7),
  (680, .union 180 7), (48, .union 180 41), (1472, .union 184 7), (869, .union 193 43), (838, .union 194 25),
  (420, .union 195 49), (654, .union 196 26), (261, .union 197 49), (2068, .union 200 7), (270, .union 200 37),
  (221, .union 201 39), (277, .union 202 25), (125, .union 202 41), (1004, .union 202 52), (34, .union 204 35),
  (846, .union 204 54), (14, .union 205 46), (904, .union 208 37), (1165, .union 208 38), (91, .union 208 41),
  (1042, .union 209 7), (50, .union 209 11), (277, .union 210 14), (93, .union 210 35), (633, .union 210 46),
  (1197, .union 212 7), (2109, .union 216 7), (678, .union 217 7), (678, .union 218 7), (257, .union 220 7),
  (422, .union 220 41), (2054, .union 224 7), (285, .union 224 13), (438, .union 225 44), (2, .union 228 13),
  (827, .union 228 42), (167, .union 228 46), (487, .union 228 47), (14, .union 229 7), (1265, .union 232 21),
  (923, .union 233 7), (923, .union 234 7), (923, .union 236 7), (2109, .union 240 7), (56, .union 241 7),
  (723, .union 241 28), (779, .union 242 7), (779, .union 244 7), (1688, .union 248 7), (2421, .union 1792 56),
  (171, .union 1792 148), (103, .union 1792 166), (257, .union 1792 169), (14, .union 1792 227), (28, .union 1793 28),
  (254, .union 1793 29), (1106, .union 1793 196), (274, .union 1793 209), (942, .union 1794 41), (508, .union 1794 161),
  (103, .union 1794 163), (737, .union 1794 225), (698, .union 1795 58), (237, .union 1795 60), (65, .union 1795 172),
  (856, .union 1796 58), (264, .union 1796 146), (394, .union 1796 198), (14, .union 1796 206), (435, .union 1796 226),
  (14, .union 1796 230), (790, .union 1797 60), (210, .union 1797 193), (2, .union 1798 177), (922, .union 1798 194),
  (76, .union 1798 201), (2181, .union 1800 7), (670, .union 1800 22), (14, .union 1800 203), (168, .union 1800 212),
  (174, .union 1801 26), (1372, .union 1801 50), (362, .union 1801 210), (268, .union 1802 19), (77, .union 1802 202),
  (1048, .union 1802 226), (171, .union 1803 49), (469, .union 1804 26), (180, .union 1804 169), (681, .union 1804 193),
  (87, .union 1804 208), (171, .union 1805 161), (2378, .union 1808 7), (229, .union 1808 29), (308, .union 1808 225),
  (696, .union 1809 11), (337, .union 1809 44), (1160, .union 1810 44), (258, .union 1810 45), (346, .union 1810 198),
  (95, .union 1812 43), (603, .union 1812 204), (2673, .union 1816 7), (218, .union 1817 7), (706, .union 1817 45),
  (150, .union 1817 46), (1074, .union 1818 7), (629, .union 1820 1793), (2181, .union 1824 7), (321, .union 1824 27),
  (237, .union 1824 51), (124, .union 1824 133), (171, .union 1824 1806), (942, .union 1825 13), (113, .union 1825 52),
  (103, .union 1825 139), (714, .union 1825 1812), (686, .union 1826 134), (491, .union 1826 1804), (731, .union 1826 1809),
  (171, .union 1827 49), (728, .union 1828 25), (545, .union 1828 26), (526, .union 1828 27), (110, .union 1828 1802),
  (171, .union 1830 14), (2498, .union 1832 7), (320, .union 1832 195), (962, .union 1833 232), (1245, .union 1834 7),
  (58, .union 1836 141), (1187, .union 1836 201), (2673, .union 1840 7), (762, .union 1841 7), (312, .union 1841 1796),
  (530, .union 1842 7), (192, .union 1842 38), (352, .union 1842 1812), (595, .union 1844 22), (479, .union 1844 197),
  (4569, .union 1848 7), (100, .union 1849 217), (100, .union 1850 218), (100, .union 1852 220), (2172, .union 1920 7),
  (95, .union 1921 7), (315, .union 1921 50), (445, .union 1921 1820), (856, .union 1922 7), (495, .union 1924 7),
  (153, .union 1924 11), (37, .union 1924 1825), (171, .union 1924 1829), (1764, .union 1928 7), (1620, .union 1936 7),
  (1764, .union 1952 7), (1074, .union 1960 7), (1811, .union 1984 7), (221, .union 1984 15), (82, .union 1984 30),
  (147, .union 1984 35), (283, .union 1984 1833), (515, .union 1985 7), (406, .union 1985 1802), (920, .union 1986 7),
  (920, .union 1988 7), (1994, .union 1992 7), (1824, .union 2000 7), (1994, .union 2016 7), (11000, .known 2047),
  (6778, .known 2046), (6778, .known 2045), (6778, .known 2043), (8513, .known 2039), (8238, .known 2031),
  (8513, .known 2015), (10000, .known 1983), (80796, .fixed 7 true)]

def sevenTree5Node4 : ShapeUnsat 11 sevenTree5Shape sevenTree5Fix4 :=
  .leaf sevenTree5Combo4 (lpPass_from_elevenFast sevenTree5Shape (shapeKnown 11 sevenTree5Shape) sevenTree5Fix4
    sevenTree5Combo4 sevenTree5Slots sevenTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree5Node4

end UnionClosedBoundary.FiniteMask
