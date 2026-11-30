import CardinalityElevenSixTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree0Combo5 : ShapeLPCombo 11 := [
  (16, .score 0), (19, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (14, .score 6), (27, .score 10), (45, .union 45 30), (20, .union 61 31),
  (11, .union 193 46), (19, .union 193 47), (19, .union 193 55), (19, .union 193 59), (123, .union 193 62),
  (44, .union 194 45), (64, .union 195 45), (41, .union 197 15), (66, .union 197 30), (47, .union 198 53),
  (5, .union 200 51), (61, .union 201 54), (12, .union 201 60), (134, .union 202 29), (15, .union 202 54),
  (1, .union 205 30), (63, .union 205 46), (75, .union 205 51), (81, .union 209 46), (89, .union 209 54),
  (47, .union 210 60), (203, .union 1027 23), (81, .union 1027 27), (80, .union 1027 39), (80, .union 1027 43),
  (195, .union 1027 57), (130, .union 1027 58), (259, .union 1027 196), (102, .union 1027 198), (254, .union 1027 200),
  (106, .union 1027 201), (263, .union 1027 204), (103, .union 1027 206), (259, .union 1027 208), (102, .union 1027 210),
  (263, .union 1027 212), (140, .union 1027 213), (103, .union 1027 214), (263, .union 1027 216), (140, .union 1027 217),
  (103, .union 1027 218), (244, .union 1027 220), (258, .union 1027 224), (4, .union 1027 225), (100, .union 1027 226),
  (263, .union 1027 228), (139, .union 1027 229), (103, .union 1027 230), (263, .union 1027 232), (139, .union 1027 233),
  (103, .union 1027 234), (243, .union 1027 236), (263, .union 1027 240), (139, .union 1027 241), (243, .union 1027 244),
  (243, .union 1027 248), (40, .union 1029 15), (20, .union 1029 225), (36, .union 1030 226), (59, .union 1033 225),
  (28, .union 1034 58), (8, .union 1034 209), (125, .union 1036 1027), (7, .union 1037 1027), (59, .union 1041 225),
  (36, .union 1042 225), (125, .union 1044 194), (7, .union 1045 1027), (125, .union 1048 1027), (3, .union 1049 226),
  (4, .union 1049 1027), (72, .union 1052 197), (7, .union 1058 58), (125, .union 1060 1027), (6, .union 1061 1027),
  (125, .union 1064 1027), (6, .union 1065 1027), (91, .union 1068 1027), (125, .union 1072 1027), (6, .union 1073 1027),
  (80, .union 1074 1027), (91, .union 1076 1027), (36, .union 1080 30), (41, .union 1080 45), (13, .union 1080 1027),
  (112, .union 1216 1027), (12, .union 1220 29), (9, .union 1220 46), (54, .union 1220 53), (50, .union 1224 29),
  (16, .union 1224 30), (9, .union 1224 226), (13, .union 1228 1027), (39, .union 1232 60), (36, .union 1232 242),
  (13, .union 1240 250), (74, .union 1248 60), (12, .union 1252 1027), (12, .union 1256 250), (12, .union 1264 1027),
  (94, .union 1792 53), (117, .union 1792 1027), (66, .union 1793 242), (51, .union 1793 249), (87, .union 1794 61),
  (42, .union 1795 61), (58, .union 1796 252), (85, .union 1796 1027), (59, .union 1796 1057), (65, .union 1797 1027),
  (28, .union 1798 1027), (117, .union 1800 252), (85, .union 1800 1027), (65, .union 1801 1027), (28, .union 1802 1027),
  (168, .union 1804 1027), (11, .union 1808 61), (191, .union 1808 1027), (65, .union 1809 60), (28, .union 1810 1058),
  (13, .union 1811 1236), (168, .union 1812 1027), (168, .union 1816 1027), (77, .union 1820 221), (33, .union 1820 1027),
  (25, .union 1824 249), (24, .union 1824 252), (152, .union 1824 1027), (44, .union 1825 60), (20, .union 1825 1052),
  (27, .union 1826 1027), (167, .union 1828 1027), (46, .union 1829 245), (167, .union 1832 1027), (76, .union 1836 237),
  (33, .union 1836 1027), (167, .union 1840 1027), (109, .union 1844 1027), (109, .union 1848 1027), (148, .union 1984 1027),
  (86, .union 1988 1027), (86, .union 1992 1027), (86, .union 2000 1027), (85, .union 2016 1027), (1100, .known 2047),
  (674, .known 2046), (604, .known 2045), (872, .known 2043), (872, .known 2039), (872, .known 2031),
  (870, .known 2015), (117, .fixed 7 false), (117, .fixed 11 false), (206, .fixed 13 false), (183, .fixed 14 false),
  (117, .fixed 19 false), (206, .fixed 21 false), (183, .fixed 22 false), (206, .fixed 25 false), (183, .fixed 26 false),
  (272, .fixed 28 false), (116, .fixed 35 false), (205, .fixed 37 false), (182, .fixed 38 false), (205, .fixed 41 false),
  (182, .fixed 42 false), (271, .fixed 44 false), (205, .fixed 49 false), (182, .fixed 50 false), (271, .fixed 52 false),
  (271, .fixed 56 false), (9715, .fixed 1027 true)]

def sixTree0Node5 : ShapeUnsat 11 sixTree0Shape sixTree0Fix5 :=
  .leaf sixTree0Combo5 (lpPass_from_elevenFast sixTree0Shape (shapeKnown 11 sixTree0Shape) sixTree0Fix5
    sixTree0Combo5 sixTree0Slots sixTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree0Node5

end UnionClosedBoundary.FiniteMask
