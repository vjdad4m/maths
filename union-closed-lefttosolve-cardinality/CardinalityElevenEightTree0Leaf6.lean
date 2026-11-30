import CardinalityElevenEightTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree0Combo6 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (10, .score 5), (9, .score 6), (9, .score 7), (29, .score 10), (32, .union 75 55),
  (86, .union 75 62), (23, .union 89 77), (2, .union 135 95), (9, .union 135 111), (12, .union 135 118),
  (9, .union 139 63), (4, .union 139 119), (23, .union 141 110), (79, .union 142 55), (9, .union 142 126),
  (5, .union 147 119), (9, .union 147 123), (9, .union 147 125), (23, .union 149 90), (57, .union 150 75),
  (19, .union 150 95), (111, .union 150 117), (4, .union 202 185), (23, .union 210 185), (23, .union 227 154),
  (60, .union 242 185), (164, .union 1792 15), (164, .union 1792 23), (164, .union 1792 27), (164, .union 1792 29),
  (164, .union 1792 30), (122, .union 1792 31), (178, .union 1792 39), (178, .union 1792 43), (178, .union 1792 45),
  (178, .union 1792 46), (111, .union 1792 47), (178, .union 1792 51), (178, .union 1792 53), (178, .union 1792 54),
  (178, .union 1792 57), (178, .union 1792 58), (111, .union 1792 59), (178, .union 1792 60), (111, .union 1792 61),
  (164, .union 1792 71), (164, .union 1792 77), (164, .union 1792 78), (122, .union 1792 79), (164, .union 1792 83),
  (164, .union 1792 85), (164, .union 1792 86), (122, .union 1792 87), (164, .union 1792 89), (164, .union 1792 90),
  (122, .union 1792 91), (164, .union 1792 92), (145, .union 1792 93), (178, .union 1792 99), (178, .union 1792 101),
  (178, .union 1792 102), (111, .union 1792 103), (178, .union 1792 105), (178, .union 1792 106), (111, .union 1792 107),
  (178, .union 1792 108), (111, .union 1792 109), (178, .union 1792 113), (178, .union 1792 114), (111, .union 1792 115),
  (178, .union 1792 116), (178, .union 1792 120), (111, .union 1792 121), (111, .union 1792 122), (164, .union 1792 135),
  (164, .union 1792 139), (164, .union 1792 141), (122, .union 1792 143), (164, .union 1792 147), (164, .union 1792 149),
  (122, .union 1792 151), (164, .union 1792 154), (122, .union 1792 155), (164, .union 1792 156), (122, .union 1792 157),
  (122, .union 1792 158), (178, .union 1792 165), (178, .union 1792 166), (111, .union 1792 167), (178, .union 1792 169),
  (178, .union 1792 170), (111, .union 1792 171), (178, .union 1792 172), (111, .union 1792 173), (111, .union 1792 174),
  (178, .union 1792 177), (178, .union 1792 178), (111, .union 1792 179), (178, .union 1792 180), (111, .union 1792 181),
  (111, .union 1792 182), (178, .union 1792 184), (111, .union 1792 186), (111, .union 1792 188), (164, .union 1792 195),
  (164, .union 1792 197), (187, .union 1792 198), (122, .union 1792 199), (164, .union 1792 201), (164, .union 1792 202),
  (122, .union 1792 203), (164, .union 1792 204), (122, .union 1792 205), (122, .union 1792 206), (164, .union 1792 209),
  (164, .union 1792 210), (122, .union 1792 211), (164, .union 1792 212), (122, .union 1792 213), (122, .union 1792 214),
  (164, .union 1792 216), (122, .union 1792 217), (122, .union 1792 220), (178, .union 1792 225), (178, .union 1792 226),
  (178, .union 1792 228), (111, .union 1792 229), (111, .union 1792 230), (178, .union 1792 232), (111, .union 1792 233),
  (111, .union 1792 234), (111, .union 1792 236), (178, .union 1792 240), (111, .union 1792 241), (111, .union 1792 244),
  (111, .union 1792 248), (23, .union 1794 29), (23, .union 1794 156), (9, .union 1794 209), (85, .union 1795 118),
  (134, .union 1796 153), (23, .union 1797 86), (23, .union 1797 92), (15, .union 1797 118), (23, .union 1797 185),
  (64, .union 1800 163), (14, .union 1800 209), (85, .union 1801 163), (23, .union 1802 85), (53, .union 1804 153),
  (7, .union 1808 15), (29, .union 1808 163), (90, .union 1808 218), (3, .union 1809 227), (85, .union 1810 227),
  (23, .union 1812 197), (23, .union 1812 216), (16, .union 1812 218), (23, .union 1816 71), (16, .union 1816 218),
  (23, .union 1824 30), (9, .union 1824 78), (23, .union 1824 201), (16, .union 1825 15), (23, .union 1825 27),
  (23, .union 1828 195), (51, .union 1828 242), (23, .union 1832 23), (23, .union 1832 83), (35, .union 1840 1825),
  (35, .union 1840 1826), (4, .union 1840 1832), (122, .union 1856 94), (35, .union 1856 110), (12, .union 1857 75),
  (22, .union 1857 1796), (28, .union 1857 1802), (22, .union 1857 1809), (9, .union 1858 62), (21, .union 1858 110),
  (10, .union 1858 139), (22, .union 1858 1793), (22, .union 1858 1800), (62, .union 1860 142), (22, .union 1860 1798),
  (28, .union 1864 110), (22, .union 1864 1793), (35, .union 1864 1824), (14, .union 1872 78), (19, .union 1872 202),
  (7, .union 1872 204), (22, .union 1872 1794), (22, .union 1872 1800), (4, .union 1888 110), (35, .union 1888 1793),
  (35, .union 1888 1794), (93, .union 1920 124), (22, .union 1920 1798), (19, .union 1920 1809), (22, .union 1920 1812),
  (45, .union 1921 1816), (39, .union 1921 1826), (22, .union 1922 1793), (28, .union 1922 1804), (35, .union 1922 1824),
  (22, .union 1924 1793), (11, .union 1924 1800), (33, .union 1924 1802), (18, .union 1924 1824), (15, .union 1928 62),
  (2, .union 1928 212), (22, .union 1928 1794), (4, .union 1928 1804), (40, .union 1928 1809), (36, .union 1936 142),
  (3, .union 1936 1793), (40, .union 1936 1798), (5, .union 1936 1824), (21, .union 1952 212), (30, .union 1952 1808),
  (23, .union 1952 1832), (18, .union 1984 124), (22, .union 1984 1793), (22, .union 1984 1794), (22, .union 1984 1800),
  (16, .union 1990 204), (7, .union 1990 1793), (1100, .known 2047), (817, .known 2046), (817, .known 2045),
  (817, .known 2043), (817, .known 2039), (817, .known 2031), (797, .known 2015), (817, .known 1983),
  (817, .known 1919), (217, .fixed 7 false), (217, .fixed 11 false), (217, .fixed 13 false), (217, .fixed 14 false),
  (217, .fixed 19 false), (217, .fixed 21 false), (217, .fixed 22 false), (217, .fixed 25 false), (217, .fixed 26 false),
  (217, .fixed 28 false), (211, .fixed 35 false), (211, .fixed 37 false), (211, .fixed 38 false), (211, .fixed 41 false),
  (211, .fixed 42 false), (211, .fixed 44 false), (211, .fixed 49 false), (211, .fixed 50 false), (211, .fixed 52 false),
  (211, .fixed 56 false), (217, .fixed 67 false), (217, .fixed 69 false), (217, .fixed 70 false), (217, .fixed 73 false),
  (217, .fixed 74 false), (217, .fixed 76 false), (217, .fixed 81 false), (217, .fixed 82 false), (217, .fixed 84 false),
  (217, .fixed 88 false), (211, .fixed 97 false), (211, .fixed 98 false), (211, .fixed 100 false), (211, .fixed 104 false),
  (211, .fixed 112 false), (217, .fixed 131 false), (217, .fixed 133 false), (217, .fixed 134 false), (217, .fixed 137 false),
  (217, .fixed 138 false), (217, .fixed 140 false), (217, .fixed 145 false), (217, .fixed 146 false), (217, .fixed 148 false),
  (217, .fixed 152 false), (211, .fixed 161 false), (211, .fixed 162 false), (211, .fixed 164 false), (211, .fixed 168 false),
  (211, .fixed 176 false), (217, .fixed 193 false), (217, .fixed 194 false), (217, .fixed 196 false), (217, .fixed 200 false),
  (217, .fixed 208 false), (211, .fixed 224 false), (72, .fixed 1027 false), (72, .fixed 1029 false), (72, .fixed 1030 false),
  (72, .fixed 1033 false), (72, .fixed 1034 false), (72, .fixed 1036 false), (72, .fixed 1041 false), (72, .fixed 1042 false),
  (72, .fixed 1044 false), (72, .fixed 1048 false), (65, .fixed 1057 false), (65, .fixed 1058 false), (65, .fixed 1060 false),
  (65, .fixed 1064 false), (65, .fixed 1072 false), (72, .fixed 1089 false), (72, .fixed 1090 false), (72, .fixed 1092 false),
  (72, .fixed 1096 false), (72, .fixed 1104 false), (65, .fixed 1120 false), (72, .fixed 1153 false), (72, .fixed 1154 false),
  (72, .fixed 1156 false), (72, .fixed 1160 false), (72, .fixed 1168 false), (65, .fixed 1184 false), (72, .fixed 1216 false),
  (16192, .fixed 1792 true)]

def eightTree0Node6 : ShapeUnsat 11 eightTree0Shape eightTree0Fix6 :=
  .leaf eightTree0Combo6 (lpPass_from_elevenFast eightTree0Shape (shapeKnown 11 eightTree0Shape) eightTree0Fix6
    eightTree0Combo6 eightTree0Slots eightTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree0Node6

end UnionClosedBoundary.FiniteMask
