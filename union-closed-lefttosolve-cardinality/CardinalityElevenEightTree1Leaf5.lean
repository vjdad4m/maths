import CardinalityElevenEightTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree1Combo5 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (9, .score 6), (7, .score 7), (27, .score 8), (33, .union 47 31),
  (33, .union 78 62), (27, .union 83 59), (1, .union 85 31), (1, .union 85 59), (35, .union 89 47),
  (6, .union 89 59), (1, .union 99 59), (1, .union 109 87), (33, .union 121 109), (49, .union 156 153),
  (49, .union 173 147), (49, .union 173 150), (13, .union 202 173), (161, .union 1792 15), (161, .union 1792 23),
  (161, .union 1792 27), (161, .union 1792 29), (161, .union 1792 30), (161, .union 1792 39), (161, .union 1792 43),
  (161, .union 1792 45), (161, .union 1792 46), (161, .union 1792 51), (161, .union 1792 53), (161, .union 1792 54),
  (161, .union 1792 57), (161, .union 1792 58), (161, .union 1792 60), (161, .union 1792 71), (161, .union 1792 75),
  (161, .union 1792 77), (128, .union 1792 78), (135, .union 1792 83), (160, .union 1792 85), (161, .union 1792 86),
  (82, .union 1792 87), (121, .union 1792 89), (161, .union 1792 90), (161, .union 1792 92), (160, .union 1792 99),
  (161, .union 1792 101), (161, .union 1792 102), (83, .union 1792 103), (161, .union 1792 105), (161, .union 1792 106),
  (161, .union 1792 108), (161, .union 1792 113), (161, .union 1792 114), (161, .union 1792 116), (161, .union 1792 120),
  (49, .union 1792 121), (185, .union 1792 135), (185, .union 1792 139), (185, .union 1792 141), (185, .union 1792 142),
  (111, .union 1792 143), (136, .union 1792 147), (185, .union 1792 149), (136, .union 1792 150), (136, .union 1792 153),
  (185, .union 1792 154), (111, .union 1792 155), (136, .union 1792 156), (160, .union 1792 157), (185, .union 1792 163),
  (185, .union 1792 165), (185, .union 1792 166), (111, .union 1792 167), (185, .union 1792 169), (185, .union 1792 170),
  (111, .union 1792 171), (185, .union 1792 172), (111, .union 1792 174), (185, .union 1792 177), (185, .union 1792 178),
  (111, .union 1792 179), (185, .union 1792 180), (111, .union 1792 181), (111, .union 1792 182), (185, .union 1792 184),
  (111, .union 1792 185), (111, .union 1792 186), (111, .union 1792 188), (185, .union 1792 195), (185, .union 1792 197),
  (185, .union 1792 198), (111, .union 1792 199), (185, .union 1792 201), (171, .union 1792 202), (111, .union 1792 203),
  (185, .union 1792 204), (111, .union 1792 205), (111, .union 1792 206), (185, .union 1792 209), (185, .union 1792 210),
  (111, .union 1792 211), (136, .union 1792 212), (111, .union 1792 213), (111, .union 1792 214), (185, .union 1792 216),
  (111, .union 1792 217), (111, .union 1792 218), (111, .union 1792 220), (136, .union 1792 225), (136, .union 1792 226),
  (111, .union 1792 227), (136, .union 1792 228), (111, .union 1792 229), (111, .union 1792 230), (185, .union 1792 232),
  (111, .union 1792 233), (111, .union 1792 234), (111, .union 1792 236), (185, .union 1792 240), (111, .union 1792 241),
  (111, .union 1792 242), (111, .union 1792 244), (111, .union 1792 248), (23, .union 1793 226), (49, .union 1794 212),
  (21, .union 1796 225), (20, .union 1797 226), (6, .union 1800 226), (49, .union 1800 228), (27, .union 1801 225),
  (13, .union 1801 1798), (13, .union 1810 1797), (13, .union 1812 1802), (13, .union 1816 1795), (13, .union 1816 1797),
  (13, .union 1825 1798), (13, .union 1825 1802), (13, .union 1825 1804), (13, .union 1825 1810), (6, .union 1825 1816),
  (13, .union 1828 1802), (13, .union 1828 1810), (13, .union 1832 1810), (13, .union 1840 1797), (7, .union 1840 1801),
  (13, .union 1840 1804), (22, .union 1856 1840), (13, .union 1857 1798), (13, .union 1857 1804), (13, .union 1857 1832),
  (13, .union 1857 1840), (13, .union 1858 1801), (40, .union 1858 1809), (13, .union 1858 1816), (14, .union 1858 1825),
  (13, .union 1858 1840), (13, .union 1860 1810), (13, .union 1860 1825), (13, .union 1860 1826), (18, .union 1860 1828),
  (46, .union 1864 1798), (33, .union 1864 1809), (13, .union 1864 1812), (14, .union 1872 1797), (21, .union 1872 1801),
  (8, .union 1872 1832), (22, .union 1888 1794), (4, .union 1888 1796), (22, .union 1888 1800), (13, .union 1888 1802),
  (13, .union 1888 1804), (13, .union 1888 1812), (5, .union 1888 1816), (37, .union 1920 1824), (68, .union 1920 1826),
  (45, .union 1920 1856), (42, .union 1920 1872), (48, .union 1921 158), (72, .union 1921 1856), (20, .union 1922 151),
  (100, .union 1922 1824), (11, .union 1923 1828), (25, .union 1924 158), (17, .union 1924 1808), (43, .union 1924 1812),
  (35, .union 1924 1860), (11, .union 1925 1802), (11, .union 1926 1801), (49, .union 1927 1808), (83, .union 1928 61),
  (38, .union 1928 158), (11, .union 1929 1810), (11, .union 1930 1840), (7, .union 1931 1798), (10, .union 1931 1816),
  (32, .union 1931 1828), (11, .union 1932 1810), (49, .union 1933 31), (17, .union 1934 1795), (32, .union 1934 1824),
  (91, .union 1936 151), (30, .union 1936 1856), (11, .union 1937 1826), (11, .union 1938 1857), (72, .union 1940 124),
  (49, .union 1941 55), (11, .union 1944 122), (19, .union 1946 1797), (30, .union 1946 1857), (15, .union 1952 109),
  (72, .union 1952 117), (72, .union 1952 122), (11, .union 1953 109), (14, .union 1954 107), (83, .union 1954 115),
  (83, .union 1954 118), (49, .union 1955 1808), (11, .union 1956 124), (49, .union 1957 1800), (14, .union 1958 47),
  (35, .union 1958 62), (11, .union 1960 107), (43, .union 1961 1794), (5, .union 1961 1810), (49, .union 1962 59),
  (49, .union 1964 1808), (11, .union 1968 117), (44, .union 1969 1800), (5, .union 1969 1828), (34, .union 1970 55),
  (15, .union 1970 62), (41, .union 1972 1804), (8, .union 1972 1825), (49, .union 1976 1793), (83, .union 1984 93),
  (83, .union 1984 94), (14, .union 1985 79), (58, .union 1985 107), (12, .union 1985 109), (11, .union 1986 79),
  (46, .union 1987 1796), (3, .union 1987 1809), (46, .union 1988 79), (49, .union 1989 1832), (43, .union 1990 1795),
  (6, .union 1990 1808), (11, .union 1992 79), (49, .union 1993 1796), (17, .union 1994 1809), (10, .union 1994 1812),
  (8, .union 1994 1872), (19, .union 1996 1795), (30, .union 1996 1802), (83, .union 2000 91), (16, .union 2001 1794),
  (33, .union 2001 1816), (49, .union 2002 1793), (39, .union 2008 1794), (10, .union 2008 1832), (11, .union 2016 109),
  (49, .union 2024 1793), (49, .union 2032 1796), (1100, .known 2047), (803, .known 2046), (803, .known 2045),
  (803, .known 2043), (803, .known 2039), (803, .known 2031), (803, .known 2015), (803, .known 1983),
  (857, .known 1919), (203, .fixed 7 false), (203, .fixed 11 false), (203, .fixed 13 false), (203, .fixed 14 false),
  (203, .fixed 19 false), (203, .fixed 21 false), (203, .fixed 22 false), (203, .fixed 25 false), (203, .fixed 26 false),
  (203, .fixed 28 false), (203, .fixed 35 false), (203, .fixed 37 false), (203, .fixed 38 false), (203, .fixed 41 false),
  (203, .fixed 42 false), (203, .fixed 44 false), (203, .fixed 49 false), (203, .fixed 50 false), (203, .fixed 52 false),
  (203, .fixed 56 false), (203, .fixed 67 false), (203, .fixed 69 false), (203, .fixed 70 false), (203, .fixed 73 false),
  (203, .fixed 74 false), (203, .fixed 76 false), (203, .fixed 81 false), (203, .fixed 82 false), (203, .fixed 84 false),
  (203, .fixed 88 false), (203, .fixed 97 false), (203, .fixed 98 false), (203, .fixed 100 false), (203, .fixed 104 false),
  (203, .fixed 112 false), (221, .fixed 131 false), (221, .fixed 133 false), (221, .fixed 134 false), (221, .fixed 137 false),
  (221, .fixed 138 false), (221, .fixed 140 false), (221, .fixed 145 false), (221, .fixed 146 false), (221, .fixed 148 false),
  (221, .fixed 152 false), (221, .fixed 161 false), (221, .fixed 162 false), (221, .fixed 164 false), (221, .fixed 168 false),
  (221, .fixed 176 false), (221, .fixed 193 false), (221, .fixed 194 false), (221, .fixed 196 false), (221, .fixed 200 false),
  (221, .fixed 208 false), (221, .fixed 224 false), (15218, .fixed 1792 true)]

def eightTree1Node5 : ShapeUnsat 11 eightTree1Shape eightTree1Fix5 :=
  .leaf eightTree1Combo5 (lpPass_from_elevenFast eightTree1Shape (shapeKnown 11 eightTree1Shape) eightTree1Fix5
    eightTree1Combo5 eightTree1Slots eightTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree1Node5

end UnionClosedBoundary.FiniteMask
