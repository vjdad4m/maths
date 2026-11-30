import CardinalityElevenFiveTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree22Combo4 : ShapeLPCombo 11 := [
  (13, .score 0), (8, .score 1), (5, .score 2), (5, .score 3), (19, .score 5),
  (13, .score 6), (9, .score 7), (27, .score 10), (91, .union 71 39), (44, .union 75 43),
  (144, .union 78 46), (23, .union 78 47), (33, .union 79 43), (22, .union 79 47), (26, .union 101 7),
  (17, .union 101 11), (87, .union 102 14), (14, .union 105 13), (91, .union 106 14), (36, .union 108 7),
  (17, .union 141 43), (169, .union 141 77), (22, .union 141 105), (19, .union 142 46), (19, .union 142 99),
  (10, .union 142 105), (79, .union 142 108), (57, .union 163 13), (81, .union 165 13), (51, .union 169 71),
  (33, .union 169 75), (93, .union 172 14), (60, .union 172 142), (101, .union 240 11), (25, .union 240 13),
  (3, .union 244 142), (81, .union 244 202), (32, .union 248 7), (48, .union 248 13), (9, .union 248 202),
  (63, .union 1027 142), (25, .union 1029 11), (23, .union 1029 75), (34, .union 1029 198), (18, .union 1030 170),
  (19, .union 1031 11), (48, .union 1033 195), (36, .union 1033 224), (22, .union 1035 197), (47, .union 1036 78),
  (29, .union 1036 197), (36, .union 1036 201), (25, .union 1036 224), (9, .union 1037 225), (36, .union 1037 228),
  (91, .union 1038 201), (217, .union 1057 15), (118, .union 1057 45), (69, .union 1057 103), (362, .union 1057 110),
  (181, .union 1057 135), (184, .union 1057 139), (126, .union 1057 166), (112, .union 1057 170), (4, .union 1057 171),
  (115, .union 1057 173), (261, .union 1057 174), (63, .union 1057 199), (67, .union 1057 203), (205, .union 1057 204),
  (265, .union 1057 205), (81, .union 1057 232), (55, .union 1057 242), (21, .union 1058 224), (39, .union 1060 202),
  (42, .union 1064 7), (61, .union 1090 195), (79, .union 1092 7), (15, .union 1094 202), (82, .union 1096 197),
  (19, .union 1098 1057), (43, .union 1100 1057), (56, .union 1153 11), (91, .union 1154 1057), (110, .union 1156 1057),
  (9, .union 1157 1057), (54, .union 1158 1057), (112, .union 1160 1057), (13, .union 1161 1057), (57, .union 1162 1057),
  (81, .union 1164 1057), (14, .union 1184 1030), (53, .union 1216 1057), (6, .union 1220 1057), (9, .union 1224 1057),
  (11, .union 1792 13), (91, .union 1792 198), (58, .union 1792 1030), (51, .union 1792 1057), (139, .union 1793 206),
  (53, .union 1794 79), (28, .union 1794 224), (103, .union 1794 1057), (70, .union 1795 1057), (115, .union 1796 1034),
  (67, .union 1796 1057), (26, .union 1796 1089), (100, .union 1797 1057), (212, .union 1798 1057), (5, .union 1799 1057),
  (45, .union 1800 75), (33, .union 1800 143), (6, .union 1800 201), (54, .union 1800 226), (42, .union 1800 228),
  (30, .union 1800 1057), (104, .union 1801 1057), (159, .union 1802 1057), (9, .union 1803 1057), (188, .union 1804 1057),
  (55, .union 1805 1057), (224, .union 1806 1057), (85, .union 1824 143), (4, .union 1826 1034), (33, .union 1828 1057),
  (30, .union 1829 236), (27, .union 1829 1030), (37, .union 1832 143), (136, .union 1856 1057), (12, .union 1857 1057),
  (67, .union 1858 1057), (96, .union 1860 1057), (100, .union 1864 1057), (5, .union 1866 1829), (35, .union 1920 202),
  (12, .union 1920 206), (128, .union 1920 1057), (59, .union 1921 1057), (114, .union 1922 1057), (144, .union 1924 1057),
  (56, .union 1926 1057), (147, .union 1928 1057), (61, .union 1930 1057), (95, .union 1932 1057), (53, .union 1984 198),
  (3, .union 1984 201), (1100, .known 2047), (727, .known 2046), (831, .known 2045), (887, .known 2043),
  (895, .known 2039), (1000, .known 2031), (119, .fixed 35 false), (138, .fixed 37 false), (173, .fixed 38 false),
  (140, .fixed 41 false), (175, .fixed 42 false), (194, .fixed 44 false), (159, .fixed 67 false), (178, .fixed 69 false),
  (213, .fixed 70 false), (180, .fixed 73 false), (215, .fixed 74 false), (234, .fixed 76 false), (189, .fixed 131 false),
  (208, .fixed 133 false), (243, .fixed 134 false), (210, .fixed 137 false), (245, .fixed 138 false), (264, .fixed 140 false),
  (82, .fixed 97 false), (117, .fixed 98 false), (135, .fixed 100 false), (138, .fixed 104 false), (112, .fixed 161 false),
  (147, .fixed 162 false), (166, .fixed 164 false), (168, .fixed 168 false), (152, .fixed 193 false), (187, .fixed 194 false),
  (206, .fixed 196 false), (208, .fixed 200 false), (5782, .fixed 1057 true)]

def fiveTree22Node4 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix4 :=
  .leaf fiveTree22Combo4 (lpPass_from_binaryGeneric fiveTree22Shape (shapeKnown 11 fiveTree22Shape) fiveTree22Fix4
    fiveTree22Combo4 fiveTree22Slots fiveTree22Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree22Node4

end UnionClosedBoundary.FiniteMask
