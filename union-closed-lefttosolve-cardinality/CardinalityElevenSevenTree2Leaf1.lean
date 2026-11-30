import CardinalityElevenSevenTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree2Combo1 : ShapeLPCombo 11 := [
  (10, .score 0), (8, .score 1), (10, .score 2), (8, .score 3), (10, .score 4),
  (10, .score 5), (15, .score 6), (29, .score 10), (29, .union 57 39), (30, .union 71 43),
  (85, .union 71 51), (33, .union 75 51), (70, .union 77 30), (10, .union 77 57), (80, .union 78 54),
  (23, .union 83 62), (95, .union 85 57), (29, .union 86 51), (12, .union 86 60), (104, .union 89 39),
  (25, .union 92 39), (21, .union 92 83), (18, .union 101 30), (7, .union 101 60), (29, .union 101 78),
  (27, .union 102 45), (59, .union 105 90), (6, .union 108 75), (1, .union 114 47), (90, .union 116 27),
  (68, .union 1027 43), (19, .union 1029 15), (6, .union 1029 75), (32, .union 1029 113), (64, .union 1030 59),
  (5, .union 1030 85), (69, .union 1033 62), (52, .union 1034 43), (29, .union 1034 59), (45, .union 1036 101),
  (24, .union 1036 102), (57, .union 1041 105), (68, .union 1042 106), (57, .union 1044 106), (69, .union 1048 108),
  (11, .union 1057 51), (46, .union 1057 86), (68, .union 1058 113), (57, .union 1060 114), (28, .union 1064 86),
  (41, .union 1064 108), (57, .union 1072 114), (23, .union 1089 92), (20, .union 1090 118), (14, .union 1090 120),
  (23, .union 1092 102), (35, .union 1096 77), (23, .union 1104 92), (23, .union 1120 92), (89, .union 1920 15),
  (39, .union 1920 94), (48, .union 1920 120), (21, .union 1920 121), (39, .union 1920 122), (91, .union 1921 47),
  (78, .union 1921 54), (92, .union 1922 31), (95, .union 1922 53), (34, .union 1923 55), (39, .union 1923 79),
  (11, .union 1923 89), (84, .union 1924 27), (86, .union 1924 29), (23, .union 1925 45), (40, .union 1925 55),
  (84, .union 1926 46), (174, .union 1928 58), (15, .union 1928 90), (85, .union 1929 75), (17, .union 1930 15),
  (89, .union 1930 46), (1, .union 1932 46), (85, .union 1932 60), (55, .union 1936 60), (115, .union 1936 99),
  (42, .union 1937 23), (21, .union 1937 57), (36, .union 1938 15), (48, .union 1938 53), (42, .union 1940 45),
  (21, .union 1940 93), (85, .union 1944 30), (74, .union 1952 61), (70, .union 1952 83), (20, .union 1952 103),
  (5, .union 1952 106), (10, .union 1953 116), (53, .union 1953 120), (4, .union 1954 57), (41, .union 1954 102),
  (39, .union 1954 107), (63, .union 1956 45), (12, .union 1960 15), (73, .union 1960 29), (24, .union 1968 43),
  (5, .union 1968 45), (34, .union 1968 90), (117, .union 1984 23), (21, .union 1986 78), (22, .union 1992 90),
  (1100, .known 2047), (792, .known 2046), (826, .known 2045), (792, .known 2043), (828, .known 2039),
  (792, .known 2031), (792, .known 2015), (691, .known 1983), (203, .fixed 7 false), (216, .fixed 11 false),
  (204, .fixed 13 false), (216, .fixed 14 false), (203, .fixed 19 false), (192, .fixed 21 false), (203, .fixed 22 false),
  (204, .fixed 25 false), (216, .fixed 26 false), (204, .fixed 28 false), (203, .fixed 35 false), (192, .fixed 37 false),
  (203, .fixed 38 false), (204, .fixed 41 false), (216, .fixed 42 false), (204, .fixed 44 false), (192, .fixed 49 false),
  (203, .fixed 50 false), (192, .fixed 52 false), (204, .fixed 56 false), (170, .fixed 67 false), (158, .fixed 69 false),
  (170, .fixed 70 false), (170, .fixed 73 false), (182, .fixed 74 false), (170, .fixed 76 false), (158, .fixed 81 false),
  (170, .fixed 82 false), (158, .fixed 84 false), (170, .fixed 88 false), (158, .fixed 97 false), (170, .fixed 98 false),
  (158, .fixed 100 false), (170, .fixed 104 false), (158, .fixed 112 false)]

def sevenTree2Node1 : ShapeUnsat 11 sevenTree2Shape sevenTree2Fix1 :=
  .leaf sevenTree2Combo1 (lpPass_from_elevenFast sevenTree2Shape (shapeKnown 11 sevenTree2Shape) sevenTree2Fix1
    sevenTree2Combo1 sevenTree2Slots sevenTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree2Node1

end UnionClosedBoundary.FiniteMask
