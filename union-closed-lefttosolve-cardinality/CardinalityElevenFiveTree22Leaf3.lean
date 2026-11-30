import CardinalityElevenFiveTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree22Combo3 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (12, .score 5),
  (12, .score 6), (12, .score 7), (23, .score 10), (20, .union 79 47), (63, .union 108 11),
  (16, .union 135 105), (101, .union 135 106), (30, .union 141 99), (71, .union 142 99), (38, .union 163 108),
  (26, .union 165 14), (75, .union 165 75), (36, .union 166 139), (20, .union 169 78), (97, .union 240 78),
  (46, .union 240 142), (43, .union 241 102), (50, .union 241 170), (92, .union 242 39), (63, .union 244 163),
  (29, .union 244 202), (26, .union 248 102), (94, .union 1027 13), (10, .union 1029 11), (66, .union 1029 201),
  (18, .union 1029 202), (94, .union 1030 204), (15, .union 1031 201), (53, .union 1033 202), (6, .union 1033 204),
  (35, .union 1033 224), (85, .union 1034 232), (94, .union 1036 224), (69, .union 1120 7), (69, .union 1184 7),
  (48, .union 1216 7), (19, .union 1792 224), (49, .union 1792 225), (85, .union 1792 226), (85, .union 1792 228),
  (117, .union 1793 43), (28, .union 1793 45), (30, .union 1793 240), (89, .union 1794 45), (95, .union 1794 46),
  (15, .union 1794 1037), (42, .union 1796 75), (117, .union 1796 77), (4, .union 1796 143), (22, .union 1796 1216),
  (19, .union 1797 201), (9, .union 1798 71), (58, .union 1798 101), (32, .union 1798 102), (87, .union 1800 141),
  (65, .union 1800 166), (80, .union 1801 14), (16, .union 1801 143), (65, .union 1802 13), (31, .union 1802 71),
  (85, .union 1804 105), (133, .union 1824 15), (25, .union 1824 39), (23, .union 1825 1795), (42, .union 1826 101),
  (23, .union 1826 1800), (12, .union 1826 1804), (77, .union 1828 139), (23, .union 1828 1793), (67, .union 1832 11),
  (27, .union 1832 13), (4, .union 1832 1795), (46, .union 1856 11), (101, .union 1856 195), (36, .union 1856 225),
  (10, .union 1857 1034), (23, .union 1857 1795), (23, .union 1857 1797), (20, .union 1857 1798), (23, .union 1857 1800),
  (75, .union 1858 169), (25, .union 1858 1824), (67, .union 1860 248), (33, .union 1860 1825), (6, .union 1864 169),
  (51, .union 1864 170), (43, .union 1864 1825), (80, .union 1888 172), (21, .union 1920 172), (101, .union 1920 197),
  (61, .union 1920 198), (22, .union 1921 46), (40, .union 1921 198), (15, .union 1921 1796), (23, .union 1921 1801),
  (15, .union 1922 1035), (15, .union 1922 1038), (23, .union 1922 1802), (22, .union 1922 1826), (77, .union 1924 71),
  (23, .union 1924 1922), (4, .union 1928 139), (69, .union 1928 1795), (23, .union 1928 1804), (3, .union 1928 1832),
  (3, .union 1952 240), (77, .union 1952 1797), (80, .union 1984 14), (1100, .known 2047), (786, .known 2046),
  (786, .known 2045), (786, .known 2043), (786, .known 2039), (1000, .known 2031), (173, .fixed 35 false),
  (173, .fixed 37 false), (173, .fixed 38 false), (173, .fixed 41 false), (173, .fixed 42 false), (173, .fixed 44 false),
  (173, .fixed 67 false), (173, .fixed 69 false), (173, .fixed 70 false), (173, .fixed 73 false), (173, .fixed 74 false),
  (173, .fixed 76 false), (173, .fixed 131 false), (173, .fixed 133 false), (173, .fixed 134 false), (173, .fixed 137 false),
  (173, .fixed 138 false), (173, .fixed 140 false), (161, .fixed 97 false), (161, .fixed 98 false), (161, .fixed 100 false),
  (161, .fixed 104 false), (161, .fixed 161 false), (161, .fixed 162 false), (161, .fixed 164 false), (161, .fixed 168 false),
  (161, .fixed 193 false), (161, .fixed 194 false), (161, .fixed 196 false), (161, .fixed 200 false), (82, .fixed 1057 false),
  (82, .fixed 1058 false), (82, .fixed 1060 false), (82, .fixed 1064 false), (82, .fixed 1089 false), (82, .fixed 1090 false),
  (82, .fixed 1092 false), (82, .fixed 1096 false), (82, .fixed 1153 false), (82, .fixed 1154 false), (82, .fixed 1156 false),
  (82, .fixed 1160 false)]

def fiveTree22Node3 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix3 :=
  .leaf fiveTree22Combo3 (lpPass_from_binaryGeneric fiveTree22Shape (shapeKnown 11 fiveTree22Shape) fiveTree22Fix3
    fiveTree22Combo3 fiveTree22Slots fiveTree22Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree22Node3

end UnionClosedBoundary.FiniteMask
