import CardinalityElevenEightTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree1Combo7 : ShapeLPCombo 11 := [
  (196, .score 0), (196, .score 1), (196, .score 2), (52, .score 3), (52, .score 4),
  (52, .score 5), (52, .score 6), (52, .score 7), (153, .score 8), (764, .union 14 7),
  (764, .union 21 7), (539, .union 27 7), (539, .union 29 7), (535, .union 30 7), (764, .union 35 7),
  (539, .union 43 7), (539, .union 45 7), (535, .union 46 7), (539, .union 51 7), (539, .union 53 7),
  (535, .union 54 7), (2668, .union 56 7), (20, .union 58 11), (25, .union 60 58), (328, .union 67 37),
  (83, .union 67 38), (888, .union 70 7), (124, .union 71 38), (539, .union 75 7), (539, .union 77 7),
  (535, .union 78 7), (539, .union 83 7), (539, .union 85 7), (535, .union 86 7), (2668, .union 88 7),
  (20, .union 88 11), (25, .union 88 14), (20, .union 89 13), (254, .union 92 37), (792, .union 92 58),
  (539, .union 99 7), (539, .union 101 7), (2586, .union 104 7), (82, .union 108 7), (2668, .union 112 7),
  (3142, .union 120 7), (785, .union 122 121), (788, .union 124 7), (531, .union 124 121), (156, .union 131 104),
  (173, .union 133 104), (248, .union 133 112), (764, .union 134 7), (539, .union 139 7), (539, .union 141 7),
  (535, .union 142 7), (539, .union 147 7), (539, .union 149 7), (535, .union 150 7), (2668, .union 152 7),
  (31, .union 153 90), (563, .union 153 114), (754, .union 154 89), (253, .union 154 108), (20, .union 154 153),
  (556, .union 156 114), (20, .union 156 133), (25, .union 156 154), (539, .union 163 7), (539, .union 165 7),
  (535, .union 166 7), (2668, .union 168 7), (513, .union 169 106), (756, .union 170 116), (792, .union 172 106),
  (257, .union 172 121), (124, .union 172 153), (2668, .union 176 7), (785, .union 177 154), (792, .union 178 116),
  (514, .union 180 170), (2864, .union 184 7), (278, .union 184 38), (1066, .union 185 7), (906, .union 188 105),
  (661, .union 188 153), (539, .union 195 7), (539, .union 197 7), (535, .union 198 7), (2223, .union 200 7),
  (117, .union 201 170), (565, .union 201 180), (445, .union 202 7), (1057, .union 202 113), (612, .union 204 169),
  (2668, .union 208 7), (248, .union 208 37), (290, .union 209 116), (785, .union 209 156), (792, .union 210 92),
  (785, .union 210 113), (51, .union 212 186), (3142, .union 216 7), (788, .union 220 7), (2668, .union 224 7),
  (20, .union 224 35), (20, .union 224 37), (25, .union 224 38), (148, .union 228 218), (3142, .union 232 7),
  (788, .union 234 7), (3142, .union 240 7), (137, .union 241 234), (30, .union 241 236), (788, .union 244 7),
  (3003, .union 248 7), (213, .union 249 7), (1091, .union 250 7), (1091, .union 252 7), (1046, .union 1792 178),
  (693, .union 1792 200), (1162, .union 1792 201), (12, .union 1792 210), (16, .union 1792 244), (1859, .union 1793 7),
  (786, .union 1794 7), (1069, .union 1794 89), (451, .union 1796 133), (203, .union 1796 226), (643, .union 1796 234),
  (557, .union 1796 242), (3022, .union 1800 7), (136, .union 1800 60), (481, .union 1801 67), (1112, .union 1801 90),
  (169, .union 1802 57), (351, .union 1802 185), (1067, .union 1802 233), (881, .union 1804 7), (248, .union 1804 56),
  (459, .union 1804 217), (2422, .union 1808 7), (736, .union 1808 131), (222, .union 1809 58), (1371, .union 1809 218),
  (1588, .union 1810 60), (1481, .union 1812 7), (107, .union 1812 185), (3181, .union 1816 7), (1072, .union 1817 7),
  (49, .union 1817 90), (335, .union 1818 38), (780, .union 1818 220), (1114, .union 1820 7), (3158, .union 1824 7),
  (507, .union 1825 225), (1087, .union 1825 236), (745, .union 1826 7), (778, .union 1826 58), (64, .union 1826 248),
  (181, .union 1828 225), (1407, .union 1828 241), (3181, .union 1832 7), (1121, .union 1833 7), (1066, .union 1834 7),
  (49, .union 1834 185), (1114, .union 1836 225), (3181, .union 1840 7), (1121, .union 1841 186), (1114, .union 1842 7),
  (1072, .union 1844 7), (42, .union 1844 37), (2997, .union 1848 7), (442, .union 1849 7), (1213, .union 1850 7),
  (818, .union 1852 7), (2315, .union 1856 7), (843, .union 1856 228), (89, .union 1857 60), (202, .union 1857 90),
  (1208, .union 1857 212), (93, .union 1857 248), (404, .union 1858 22), (1183, .union 1858 226), (1588, .union 1860 7),
  (3181, .union 1864 7), (1072, .union 1865 7), (49, .union 1865 90), (1114, .union 1866 7), (1114, .union 1868 217),
  (3151, .union 1872 7), (30, .union 1872 11), (726, .union 1873 7), (395, .union 1873 90), (1114, .union 1874 7),
  (376, .union 1876 7), (739, .union 1876 242), (2997, .union 1880 7), (442, .union 1881 7), (435, .union 1882 7),
  (435, .union 1884 7), (3181, .union 1888 7), (1121, .union 1889 7), (718, .union 1890 169), (214, .union 1890 172),
  (183, .union 1890 224), (1066, .union 1892 7), (49, .union 1892 242), (2997, .union 1896 7), (442, .union 1897 7),
  (435, .union 1898 7), (435, .union 1900 7), (2997, .union 1904 7), (442, .union 1905 7), (435, .union 1906 7),
  (435, .union 1908 7), (484, .union 1912 22), (179, .union 1912 69), (535, .union 1912 102), (443, .union 1912 105),
  (452, .union 1912 108), (452, .union 1912 122), (63, .union 1912 233), (3158, .union 1920 7), (745, .union 1921 7),
  (524, .union 1921 114), (324, .union 1921 209), (892, .union 1922 19), (248, .union 1922 168), (448, .union 1922 228),
  (761, .union 1924 57), (826, .union 1924 204), (3181, .union 1928 7), (1121, .union 1929 7), (912, .union 1930 57),
  (202, .union 1930 88), (1066, .union 1932 7), (49, .union 1932 204), (3181, .union 1936 7), (1072, .union 1937 7),
  (49, .union 1937 218), (1114, .union 1938 7), (248, .union 1940 152), (211, .union 1940 176), (614, .union 1940 177),
  (41, .union 1940 225), (2997, .union 1944 7), (442, .union 1945 7), (435, .union 1946 7), (682, .union 1948 7),
  (3181, .union 1952 7), (82, .union 1953 106), (1039, .union 1953 108), (1114, .union 1954 7), (1072, .union 1956 7),
  (42, .union 1956 180), (2997, .union 1960 7), (442, .union 1961 7), (682, .union 1962 7), (435, .union 1964 7),
  (2997, .union 1968 7), (442, .union 1969 7), (1481, .union 1970 7), (2118, .union 1972 7), (124, .union 1976 134),
  (452, .union 1976 170), (452, .union 1976 172), (443, .union 1976 177), (336, .union 1976 202), (578, .union 1976 212),
  (223, .union 1976 242), (3181, .union 1984 7), (1108, .union 1985 7), (12, .union 1985 108), (351, .union 1986 204),
  (763, .union 1986 244), (1078, .union 1988 7), (36, .union 1988 176), (3690, .union 1992 7), (1604, .union 1993 7),
  (435, .union 1994 7), (1310, .union 1996 7), (2997, .union 2000 7), (767, .union 2001 7), (446, .union 2002 7),
  (435, .union 2004 7), (872, .union 2008 13), (99, .union 2008 14), (127, .union 2008 21), (195, .union 2008 114),
  (443, .union 2008 153), (452, .union 2008 156), (171, .union 2008 180), (249, .union 2008 210), (2997, .union 2016 7),
  (949, .union 2017 7), (1800, .union 2018 7), (1277, .union 2020 7), (823, .union 2024 11), (43, .union 2024 38),
  (452, .union 2024 106), (395, .union 2024 186), (443, .union 2024 233), (452, .union 2024 236), (108, .union 2032 35),
  (713, .union 2032 69), (493, .union 2032 105), (443, .union 2032 209), (452, .union 2032 226), (399, .union 2032 228),
  (331, .union 2040 122), (248, .union 2040 124), (547, .union 2040 180), (885, .union 2040 249), (11000, .known 2047),
  (5885, .known 2046), (5874, .known 2045), (5874, .known 2043), (8916, .known 2039), (8916, .known 2031),
  (8916, .known 2015), (8916, .known 1983), (8916, .known 1919), (200486, .fixed 7 true), (1906, .fixed 25 false),
  (1902, .fixed 26 false), (1902, .fixed 28 false), (1906, .fixed 41 false), (1902, .fixed 42 false), (1902, .fixed 44 false),
  (1906, .fixed 49 false), (1902, .fixed 50 false), (1902, .fixed 52 false), (1906, .fixed 73 false), (1902, .fixed 74 false),
  (1902, .fixed 76 false), (1906, .fixed 81 false), (1902, .fixed 82 false), (1902, .fixed 84 false), (1906, .fixed 97 false),
  (1902, .fixed 98 false), (1902, .fixed 100 false), (1906, .fixed 137 false), (1902, .fixed 138 false), (1902, .fixed 140 false),
  (1906, .fixed 145 false), (1902, .fixed 146 false), (1902, .fixed 148 false), (1906, .fixed 161 false), (1902, .fixed 162 false),
  (1902, .fixed 164 false), (1906, .fixed 193 false), (1902, .fixed 194 false), (1902, .fixed 196 false)]

def eightTree1Node7 : ShapeUnsat 11 eightTree1Shape eightTree1Fix7 :=
  .leaf eightTree1Combo7 (lpPass_from_elevenFast eightTree1Shape (shapeKnown 11 eightTree1Shape) eightTree1Fix7
    eightTree1Combo7 eightTree1Slots eightTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree1Node7

end UnionClosedBoundary.FiniteMask
