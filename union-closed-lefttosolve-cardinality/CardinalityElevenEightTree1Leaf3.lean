import CardinalityElevenEightTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree1Combo3 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (10, .score 5), (10, .score 6), (7, .score 7), (25, .score 8), (62, .union 47 31),
  (62, .union 91 87), (60, .union 110 103), (24, .union 121 107), (29, .union 121 118), (12, .union 122 121),
  (2, .union 124 87), (5, .union 124 103), (63, .union 143 59), (2, .union 143 91), (4, .union 143 110),
  (24, .union 143 117), (28, .union 157 155), (3, .union 171 167), (19, .union 179 167), (26, .union 179 171),
  (49, .union 179 173), (72, .union 188 167), (92, .union 199 174), (24, .union 203 171), (45, .union 203 173),
  (42, .union 205 171), (20, .union 205 188), (92, .union 206 182), (90, .union 220 186), (15, .union 233 218),
  (76, .union 248 227), (79, .union 1793 233), (94, .union 1793 242), (18, .union 1793 248), (3, .union 1794 186),
  (93, .union 1794 213), (94, .union 1794 230), (51, .union 1796 218), (96, .union 1796 229), (36, .union 1800 217),
  (94, .union 1800 236), (112, .union 1801 1798), (45, .union 1802 1797), (58, .union 1808 217), (67, .union 1808 241),
  (112, .union 1809 1804), (69, .union 1810 1797), (68, .union 1812 1802), (94, .union 1824 185), (3, .union 1824 220),
  (94, .union 1824 244), (20, .union 1825 1810), (23, .union 1825 1812), (2, .union 1828 1801), (112, .union 1828 1816),
  (40, .union 1832 1795), (94, .union 1856 181), (1, .union 1856 213), (29, .union 1856 241), (74, .union 1857 1840),
  (42, .union 1858 1832), (114, .union 1860 1826), (74, .union 1864 1795), (40, .union 1864 1840), (94, .union 1888 234),
  (22, .union 1888 1812), (94, .union 1920 211), (92, .union 1920 214), (26, .union 1920 218), (2, .union 1920 1889),
  (31, .union 1921 61), (72, .union 1921 1858), (42, .union 1921 1872), (26, .union 1922 203), (2, .union 1922 233),
  (2, .union 1922 1809), (41, .union 1922 1857), (72, .union 1922 1872), (8, .union 1923 1796), (26, .union 1923 1800),
  (32, .union 1924 61), (91, .union 1924 158), (20, .union 1924 227), (34, .union 1925 1800), (32, .union 1926 1808),
  (14, .union 1928 151), (2, .union 1928 199), (32, .union 1928 205), (23, .union 1928 1810), (72, .union 1928 1825),
  (34, .union 1929 1796), (32, .union 1930 1856), (32, .union 1932 1808), (78, .union 1936 151), (65, .union 1936 155),
  (34, .union 1937 1856), (32, .union 1938 1832), (8, .union 1940 94), (25, .union 1940 118), (32, .union 1944 62),
  (30, .union 1952 62), (41, .union 1952 117), (51, .union 1952 122), (22, .union 1952 124), (36, .union 1953 107),
  (29, .union 1954 55), (5, .union 1954 115), (34, .union 1956 55), (2, .union 1960 47), (29, .union 1960 109),
  (4, .union 1960 157), (34, .union 1968 124), (29, .union 1984 93), (54, .union 1984 94), (61, .union 1984 157),
  (36, .union 1985 109), (29, .union 1986 79), (5, .union 1986 107), (34, .union 1988 93), (34, .union 1992 79),
  (34, .union 2000 115), (26, .union 2016 115), (10, .union 2016 118), (1100, .known 2047), (797, .known 2046),
  (794, .known 2045), (794, .known 2043), (794, .known 2039), (794, .known 2031), (797, .known 2015),
  (797, .known 1983), (852, .known 1919), (195, .fixed 7 false), (195, .fixed 11 false), (195, .fixed 13 false),
  (194, .fixed 14 false), (195, .fixed 19 false), (195, .fixed 21 false), (194, .fixed 22 false), (195, .fixed 25 false),
  (194, .fixed 26 false), (194, .fixed 28 false), (196, .fixed 35 false), (196, .fixed 37 false), (195, .fixed 38 false),
  (196, .fixed 41 false), (195, .fixed 42 false), (195, .fixed 44 false), (196, .fixed 49 false), (195, .fixed 50 false),
  (195, .fixed 52 false), (195, .fixed 56 false), (196, .fixed 67 false), (196, .fixed 69 false), (195, .fixed 70 false),
  (196, .fixed 73 false), (195, .fixed 74 false), (195, .fixed 76 false), (196, .fixed 81 false), (195, .fixed 82 false),
  (195, .fixed 84 false), (195, .fixed 88 false), (197, .fixed 97 false), (196, .fixed 98 false), (196, .fixed 100 false),
  (196, .fixed 104 false), (196, .fixed 112 false), (214, .fixed 131 false), (214, .fixed 133 false), (213, .fixed 134 false),
  (214, .fixed 137 false), (213, .fixed 138 false), (213, .fixed 140 false), (214, .fixed 145 false), (213, .fixed 146 false),
  (213, .fixed 148 false), (213, .fixed 152 false), (215, .fixed 161 false), (214, .fixed 162 false), (214, .fixed 164 false),
  (214, .fixed 168 false), (214, .fixed 176 false), (215, .fixed 193 false), (214, .fixed 194 false), (214, .fixed 196 false),
  (214, .fixed 200 false), (214, .fixed 208 false), (215, .fixed 224 false), (227, .fixed 1792 false), (148, .fixed 15 false),
  (148, .fixed 23 false), (148, .fixed 27 false), (148, .fixed 29 false), (147, .fixed 30 false), (149, .fixed 39 false),
  (149, .fixed 43 false), (149, .fixed 45 false), (148, .fixed 46 false), (149, .fixed 51 false), (149, .fixed 53 false),
  (148, .fixed 54 false), (149, .fixed 57 false), (148, .fixed 58 false), (148, .fixed 60 false), (149, .fixed 71 false),
  (149, .fixed 75 false), (149, .fixed 77 false), (148, .fixed 78 false), (149, .fixed 83 false), (149, .fixed 85 false),
  (148, .fixed 86 false), (149, .fixed 89 false), (148, .fixed 90 false), (148, .fixed 92 false), (151, .fixed 99 false),
  (151, .fixed 101 false), (149, .fixed 102 false), (151, .fixed 105 false), (149, .fixed 106 false), (149, .fixed 108 false),
  (151, .fixed 113 false), (149, .fixed 114 false), (149, .fixed 116 false), (149, .fixed 120 false), (173, .fixed 135 false),
  (173, .fixed 139 false), (173, .fixed 141 false), (172, .fixed 142 false), (173, .fixed 147 false), (173, .fixed 149 false),
  (172, .fixed 150 false), (173, .fixed 153 false), (172, .fixed 154 false), (172, .fixed 156 false), (174, .fixed 163 false),
  (174, .fixed 165 false), (173, .fixed 166 false), (174, .fixed 169 false), (173, .fixed 170 false), (173, .fixed 172 false),
  (174, .fixed 177 false), (173, .fixed 178 false), (173, .fixed 180 false), (173, .fixed 184 false), (174, .fixed 195 false),
  (174, .fixed 197 false), (173, .fixed 198 false), (174, .fixed 201 false), (173, .fixed 202 false), (173, .fixed 204 false),
  (174, .fixed 209 false), (173, .fixed 210 false), (173, .fixed 212 false), (173, .fixed 216 false), (176, .fixed 225 false),
  (174, .fixed 226 false), (174, .fixed 228 false), (174, .fixed 232 false), (174, .fixed 240 false)]

def eightTree1Node3 : ShapeUnsat 11 eightTree1Shape eightTree1Fix3 :=
  .leaf eightTree1Combo3 (lpPass_from_elevenFast eightTree1Shape (shapeKnown 11 eightTree1Shape) eightTree1Fix3
    eightTree1Combo3 eightTree1Slots eightTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree1Node3

end UnionClosedBoundary.FiniteMask
