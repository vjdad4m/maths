import CardinalityElevenSevenTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree2Combo2 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (10, .score 3), (10, .score 4),
  (10, .score 5), (6, .score 6), (18, .score 10), (43, .union 19 13), (42, .union 29 7),
  (42, .union 30 7), (71, .union 35 25), (42, .union 37 25), (71, .union 42 22), (85, .union 44 7),
  (42, .union 46 7), (139, .union 49 7), (187, .union 56 7), (17, .union 57 7), (88, .union 58 7),
  (2, .union 60 21), (27, .union 60 37), (25, .union 70 26), (25, .union 70 42), (25, .union 70 50),
  (55, .union 70 57), (16, .union 71 57), (25, .union 73 21), (12, .union 74 49), (132, .union 74 52),
  (23, .union 75 7), (25, .union 75 35), (58, .union 76 7), (39, .union 76 50), (55, .union 81 42),
  (15, .union 81 53), (81, .union 82 7), (16, .union 83 26), (48, .union 83 44), (139, .union 84 41),
  (42, .union 84 43), (9, .union 88 19), (114, .union 90 7), (12, .union 90 41), (124, .union 92 7),
  (2, .union 92 51), (39, .union 97 26), (15, .union 98 7), (25, .union 100 77), (67, .union 101 7),
  (216, .union 104 7), (21, .union 105 7), (16, .union 105 83), (32, .union 108 21), (216, .union 112 7),
  (37, .union 113 74), (11, .union 113 100), (21, .union 114 7), (27, .union 114 77), (25, .union 114 99),
  (39, .union 116 11), (1, .union 116 43), (32, .union 116 75), (172, .union 120 7), (15, .union 1027 38),
  (14, .union 1027 88), (33, .union 1027 97), (8, .union 1029 52), (54, .union 1029 116), (62, .union 1030 88),
  (98, .union 1033 7), (15, .union 1034 7), (83, .union 1034 76), (98, .union 1036 7), (41, .union 1041 7),
  (57, .union 1041 100), (72, .union 1042 7), (26, .union 1042 19), (98, .union 1044 7), (134, .union 1048 7),
  (20, .union 1049 7), (20, .union 1052 7), (98, .union 1057 7), (45, .union 1058 113), (52, .union 1058 114),
  (98, .union 1060 7), (134, .union 1064 7), (20, .union 1065 7), (20, .union 1066 7), (20, .union 1068 7),
  (134, .union 1072 7), (20, .union 1073 7), (20, .union 1074 7), (20, .union 1076 7), (66, .union 1080 7),
  (14, .union 1089 7), (17, .union 1089 82), (76, .union 1089 98), (20, .union 1089 1050), (94, .union 1090 108),
  (33, .union 1090 113), (12, .union 1091 7), (127, .union 1092 7), (12, .union 1093 7), (8, .union 1094 54),
  (4, .union 1094 100), (163, .union 1096 7), (58, .union 1097 7), (58, .union 1098 7), (58, .union 1100 7),
  (163, .union 1104 7), (58, .union 1105 7), (58, .union 1106 7), (58, .union 1108 7), (104, .union 1112 7),
  (163, .union 1120 7), (58, .union 1121 7), (58, .union 1122 7), (58, .union 1124 7), (104, .union 1128 7),
  (104, .union 1136 7), (77, .union 1920 11), (77, .union 1920 14), (42, .union 1920 27), (77, .union 1920 38),
  (40, .union 1920 51), (28, .union 1920 98), (153, .union 1921 7), (84, .union 1921 100), (37, .union 1922 19),
  (14, .union 1922 67), (1, .union 1922 77), (80, .union 1922 78), (82, .union 1922 82), (22, .union 1922 88),
  (11, .union 1923 52), (61, .union 1923 98), (26, .union 1924 77), (80, .union 1924 85), (77, .union 1924 86),
  (38, .union 1924 99), (16, .union 1924 105), (72, .union 1925 105), (12, .union 1926 55), (14, .union 1926 70),
  (47, .union 1926 81), (293, .union 1928 7), (56, .union 1929 21), (35, .union 1929 28), (17, .union 1929 99),
  (31, .union 1929 121), (87, .union 1930 50), (18, .union 1930 71), (3, .union 1930 86), (31, .union 1930 122),
  (60, .union 1932 7), (79, .union 1932 67), (42, .union 1936 13), (44, .union 1936 22), (28, .union 1936 53),
  (35, .union 1936 54), (52, .union 1936 67), (93, .union 1936 69), (139, .union 1937 7), (114, .union 1938 7),
  (25, .union 1938 81), (101, .union 1940 7), (38, .union 1940 25), (205, .union 1944 7), (75, .union 1952 7),
  (52, .union 1952 69), (27, .union 1952 81), (126, .union 1952 89), (13, .union 1952 101), (139, .union 1953 7),
  (59, .union 1954 60), (80, .union 1954 102), (139, .union 1956 7), (205, .union 1960 7), (205, .union 1968 7),
  (225, .union 1984 7), (71, .union 1984 26), (42, .union 1984 45), (1, .union 1984 116), (49, .union 1985 7),
  (18, .union 1985 44), (126, .union 1985 106), (7, .union 1986 7), (31, .union 1986 13), (155, .union 1986 73),
  (39, .union 1988 14), (46, .union 1988 37), (108, .union 1988 88), (260, .union 1992 7), (63, .union 1994 7),
  (63, .union 1996 7), (260, .union 2000 7), (63, .union 2001 7), (145, .union 2002 7), (260, .union 2016 7),
  (63, .union 2017 7), (91, .union 2018 7), (63, .union 2020 7), (19, .union 2024 35), (12, .union 2024 81),
  (108, .union 2024 97), (116, .union 2032 28), (23, .union 2032 38), (1100, .known 2047), (679, .known 2046),
  (679, .known 2045), (679, .known 2043), (787, .known 2039), (787, .known 2031), (787, .known 2015),
  (875, .known 1983), (7854, .fixed 7 true)]

def sevenTree2Node2 : ShapeUnsat 11 sevenTree2Shape sevenTree2Fix2 :=
  .leaf sevenTree2Combo2 (lpPass_from_elevenFast sevenTree2Shape (shapeKnown 11 sevenTree2Shape) sevenTree2Fix2
    sevenTree2Combo2 sevenTree2Slots sevenTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree2Node2

end UnionClosedBoundary.FiniteMask
