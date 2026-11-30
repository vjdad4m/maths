import CardinalityElevenEightTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree1Combo4 : ShapeLPCombo 11 := [
  (135, .score 0), (135, .score 1), (128, .score 2), (135, .score 3), (70, .score 4),
  (70, .score 5), (70, .score 6), (70, .score 7), (190, .score 8), (615, .union 30 15),
  (615, .union 46 15), (384, .union 51 15), (99, .union 55 15), (286, .union 57 15), (954, .union 58 15),
  (443, .union 71 15), (357, .union 71 54), (172, .union 77 15), (370, .union 78 58), (399, .union 83 15),
  (523, .union 83 54), (394, .union 85 60), (410, .union 86 60), (99, .union 86 62), (940, .union 89 51),
  (384, .union 89 60), (1324, .union 90 15), (441, .union 99 15), (1282, .union 101 15), (2, .union 101 57),
  (99, .union 101 61), (741, .union 115 15), (813, .union 117 15), (2, .union 118 15), (25, .union 121 59),
  (741, .union 122 15), (813, .union 124 15), (614, .union 135 15), (90, .union 141 105), (434, .union 141 120),
  (34, .union 149 116), (668, .union 153 106), (539, .union 154 15), (758, .union 154 116), (28, .union 155 15),
  (1055, .union 156 15), (266, .union 156 106), (64, .union 156 113), (100, .union 157 15), (937, .union 163 120),
  (388, .union 163 153), (636, .union 165 114), (378, .union 166 15), (636, .union 166 108), (370, .union 166 149),
  (747, .union 169 108), (577, .union 169 114), (78, .union 170 150), (28, .union 171 154), (1344, .union 172 15),
  (385, .union 177 15), (549, .union 177 139), (1909, .union 178 15), (34, .union 180 120), (800, .union 180 142),
  (352, .union 180 147), (269, .union 180 153), (155, .union 180 179), (815, .union 182 15), (415, .union 184 102),
  (508, .union 184 165), (714, .union 188 113), (100, .union 188 173), (1325, .union 195 15), (118, .union 197 29),
  (502, .union 197 102), (764, .union 197 184), (147, .union 198 15), (998, .union 198 113), (240, .union 198 165),
  (100, .union 199 167), (58, .union 201 116), (289, .union 201 149), (938, .union 201 170), (40, .union 201 172),
  (507, .union 202 150), (26, .union 203 106), (250, .union 204 15), (242, .union 204 106), (100, .union 205 116),
  (735, .union 209 15), (120, .union 209 184), (780, .union 209 202), (101, .union 210 46), (371, .union 210 92),
  (120, .union 210 106), (120, .union 210 113), (34, .union 210 116), (186, .union 210 135), (184, .union 210 139),
  (691, .union 210 149), (100, .union 210 174), (1813, .union 212 15), (494, .union 214 186), (561, .union 216 15),
  (471, .union 216 29), (1695, .union 225 15), (1173, .union 226 15), (51, .union 226 27), (241, .union 227 15),
  (500, .union 227 213), (36, .union 228 99), (2279, .union 240 15), (1456, .union 241 15), (1039, .union 248 15),
  (799, .union 1793 23), (465, .union 1793 39), (290, .union 1793 54), (526, .union 1793 229), (2081, .union 1794 15),
  (99, .union 1795 87), (416, .union 1795 217), (437, .union 1795 228), (741, .union 1796 15), (525, .union 1796 77),
  (874, .union 1796 85), (624, .union 1797 57), (400, .union 1797 83), (874, .union 1798 86), (150, .union 1798 226),
  (799, .union 1800 45), (1282, .union 1800 228), (210, .union 1801 29), (742, .union 1801 218), (197, .union 1802 60),
  (429, .union 1802 78), (326, .union 1802 217), (314, .union 1804 213), (97, .union 1804 229), (613, .union 1804 233),
  (2665, .union 1808 15), (874, .union 1809 53), (47, .union 1809 99), (744, .union 1809 181), (560, .union 1810 27),
  (1106, .union 1810 232), (128, .union 1811 27), (1656, .union 1812 15), (83, .union 1812 216), (214, .union 1813 225),
  (214, .union 1814 226), (2, .union 1816 83), (800, .union 1816 99), (232, .union 1816 214), (632, .union 1816 234),
  (128, .union 1817 232), (128, .union 1818 15), (214, .union 1820 57), (916, .union 1824 15), (334, .union 1824 39),
  (600, .union 1824 230), (815, .union 1824 236), (99, .union 1825 103), (38, .union 1825 226), (1529, .union 1825 244),
  (611, .union 1826 43), (84, .union 1826 46), (115, .union 1826 85), (248, .union 1826 186), (191, .union 1826 229),
  (417, .union 1826 248), (128, .union 1827 15), (1739, .union 1828 15), (214, .union 1829 240), (214, .union 1830 54),
  (1666, .union 1832 15), (128, .union 1833 43), (128, .union 1834 75), (70, .union 1836 181), (144, .union 1836 232),
  (2380, .union 1840 15), (972, .union 1841 15), (972, .union 1842 15), (1058, .union 1844 15), (972, .union 1848 15),
  (2481, .union 1856 15), (184, .union 1856 30), (742, .union 1857 185), (815, .union 1857 220), (110, .union 1857 234),
  (509, .union 1858 53), (794, .union 1858 216), (363, .union 1858 232), (88, .union 1859 15), (40, .union 1859 232),
  (283, .union 1860 226), (1456, .union 1860 242), (214, .union 1861 228), (214, .union 1862 15), (1666, .union 1864 15),
  (128, .union 1865 232), (128, .union 1866 233), (214, .union 1868 230), (2380, .union 1872 15), (972, .union 1873 15),
  (972, .union 1874 15), (1058, .union 1876 15), (972, .union 1880 15), (2380, .union 1888 15), (972, .union 1889 15),
  (972, .union 1890 15), (1058, .union 1892 15), (972, .union 1896 15), (800, .union 1904 150), (587, .union 1904 179),
  (274, .union 1904 209), (156, .union 1904 212), (99, .union 1908 110), (196, .union 1920 57), (1012, .union 1920 92),
  (716, .union 1920 121), (742, .union 1920 211), (416, .union 1921 15), (359, .union 1921 180), (892, .union 1921 204),
  (695, .union 1922 114), (972, .union 1922 147), (130, .union 1923 15), (1614, .union 1924 15), (125, .union 1924 120),
  (216, .union 1925 15), (115, .union 1926 15), (100, .union 1926 151), (1667, .union 1928 15), (130, .union 1929 15),
  (130, .union 1930 15), (31, .union 1932 15), (84, .union 1932 158), (100, .union 1932 206), (2381, .union 1936 15),
  (973, .union 1937 15), (973, .union 1938 15), (1052, .union 1940 15), (8, .union 1940 158), (973, .union 1944 15),
  (2381, .union 1952 15), (973, .union 1953 15), (965, .union 1954 15), (8, .union 1954 158), (1060, .union 1956 15),
  (973, .union 1960 15), (1234, .union 1968 105), (276, .union 1968 141), (308, .union 1968 170), (1, .union 1969 116),
  (1, .union 1970 59), (101, .union 1972 184), (1, .union 1976 116), (2381, .union 1984 15), (965, .union 1985 15),
  (8, .union 1985 139), (973, .union 1986 15), (1060, .union 1988 15), (973, .union 1992 15), (611, .union 2000 75),
  (26, .union 2000 91), (99, .union 2000 93), (99, .union 2000 94), (981, .union 2000 116), (1, .union 2001 210),
  (1, .union 2002 202), (13, .union 2004 113), (88, .union 2004 214), (1, .union 2008 203), (466, .union 2016 102),
  (26, .union 2016 107), (99, .union 2016 109), (812, .union 2016 118), (377, .union 2016 120), (36, .union 2016 202),
  (1, .union 2017 170), (1, .union 2018 106), (101, .union 2020 77), (1, .union 2024 77), (975, .union 2032 177),
  (11000, .known 2047), (7174, .known 2046), (7174, .known 2045), (7313, .known 2043), (7174, .known 2039),
  (8537, .known 2031), (8537, .known 2015), (8537, .known 1983), (8539, .known 1919), (1220, .fixed 7 false),
  (1174, .fixed 11 false), (1220, .fixed 13 false), (1220, .fixed 14 false), (1628, .fixed 19 false), (1675, .fixed 21 false),
  (1675, .fixed 22 false), (1628, .fixed 25 false), (1628, .fixed 26 false), (1675, .fixed 28 false), (1628, .fixed 35 false),
  (1675, .fixed 37 false), (1675, .fixed 38 false), (1628, .fixed 41 false), (1628, .fixed 42 false), (1675, .fixed 44 false),
  (2083, .fixed 49 false), (2083, .fixed 50 false), (2129, .fixed 52 false), (2083, .fixed 56 false), (1628, .fixed 67 false),
  (1675, .fixed 69 false), (1675, .fixed 70 false), (1628, .fixed 73 false), (1628, .fixed 74 false), (1675, .fixed 76 false),
  (2083, .fixed 81 false), (2083, .fixed 82 false), (2129, .fixed 84 false), (2083, .fixed 88 false), (2083, .fixed 97 false),
  (2083, .fixed 98 false), (2129, .fixed 100 false), (2083, .fixed 104 false), (2537, .fixed 112 false), (1629, .fixed 131 false),
  (1675, .fixed 133 false), (1675, .fixed 134 false), (1629, .fixed 137 false), (1629, .fixed 138 false), (1675, .fixed 140 false),
  (2083, .fixed 145 false), (2083, .fixed 146 false), (2130, .fixed 148 false), (2083, .fixed 152 false), (2083, .fixed 161 false),
  (2083, .fixed 162 false), (2130, .fixed 164 false), (2083, .fixed 168 false), (2538, .fixed 176 false), (2083, .fixed 193 false),
  (2083, .fixed 194 false), (2130, .fixed 196 false), (2083, .fixed 200 false), (2538, .fixed 208 false), (2538, .fixed 224 false),
  (2672, .fixed 1792 false), (88526, .fixed 15 true)]

def eightTree1Node4 : ShapeUnsat 11 eightTree1Shape eightTree1Fix4 :=
  .leaf eightTree1Combo4 (lpPass_from_elevenFast eightTree1Shape (shapeKnown 11 eightTree1Shape) eightTree1Fix4
    eightTree1Combo4 eightTree1Slots eightTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree1Node4

end UnionClosedBoundary.FiniteMask
