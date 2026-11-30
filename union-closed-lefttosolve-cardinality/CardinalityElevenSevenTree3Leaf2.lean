import CardinalityElevenSevenTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree3Combo2 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (12, .score 5), (12, .score 6), (18, .score 7), (43, .union 29 7), (43, .union 42 7),
  (3, .union 42 19), (41, .union 44 26), (34, .union 49 44), (38, .union 50 11), (43, .union 53 7),
  (7, .union 53 13), (47, .union 56 7), (81, .union 57 7), (81, .union 58 7), (43, .union 67 14),
  (41, .union 67 25), (26, .union 67 49), (42, .union 67 60), (41, .union 69 49), (70, .union 69 56),
  (7, .union 70 26), (39, .union 76 60), (43, .union 81 7), (8, .union 81 41), (39, .union 82 42),
  (106, .union 88 38), (41, .union 88 69), (10, .union 88 70), (81, .union 89 7), (47, .union 90 7),
  (10, .union 90 39), (24, .union 90 76), (81, .union 92 7), (32, .union 97 25), (25, .union 97 27),
  (37, .union 97 29), (41, .union 97 76), (35, .union 98 11), (41, .union 98 14), (53, .union 98 28),
  (13, .union 98 52), (14, .union 98 81), (4, .union 99 11), (37, .union 99 26), (39, .union 99 56),
  (72, .union 100 25), (55, .union 100 27), (28, .union 100 86), (43, .union 102 7), (11, .union 102 25),
  (26, .union 102 26), (47, .union 104 7), (108, .union 104 19), (2, .union 104 35), (81, .union 105 7),
  (81, .union 106 21), (81, .union 108 7), (157, .union 112 7), (53, .union 113 7), (28, .union 113 76),
  (81, .union 114 13), (23, .union 116 14), (59, .union 116 15), (83, .union 120 7), (2, .union 1920 11),
  (2, .union 1920 35), (80, .union 1920 43), (80, .union 1920 45), (80, .union 1920 46), (10, .union 1920 53),
  (2, .union 1920 67), (2, .union 1920 70), (75, .union 1920 85), (2, .union 1921 19), (71, .union 1921 42),
  (77, .union 1921 51), (79, .union 1921 84), (38, .union 1921 86), (5, .union 1922 7), (2, .union 1922 22),
  (103, .union 1922 28), (2, .union 1922 38), (76, .union 1922 84), (80, .union 1922 101), (41, .union 1923 41),
  (80, .union 1923 54), (35, .union 1923 83), (2, .union 1924 14), (2, .union 1924 21), (80, .union 1924 30),
  (53, .union 1924 75), (117, .union 1924 82), (14, .union 1924 86), (2, .union 1925 37), (108, .union 1925 41),
  (45, .union 1925 83), (3, .union 1926 51), (72, .union 1926 73), (80, .union 1926 77), (94, .union 1928 7),
  (42, .union 1928 19), (1, .union 1928 35), (117, .union 1928 50), (16, .union 1928 70), (43, .union 1929 23),
  (19, .union 1929 37), (91, .union 1929 81), (5, .union 1929 85), (24, .union 1930 22), (7, .union 1930 37),
  (46, .union 1930 38), (80, .union 1930 44), (115, .union 1932 7), (21, .union 1932 53), (21, .union 1932 97),
  (209, .union 1936 7), (61, .union 1936 71), (37, .union 1937 37), (120, .union 1937 70), (51, .union 1938 52),
  (27, .union 1938 75), (80, .union 1938 78), (89, .union 1940 37), (69, .union 1940 39), (159, .union 1944 7),
  (10, .union 1952 7), (42, .union 1952 21), (45, .union 1952 26), (18, .union 1952 71), (156, .union 1952 74),
  (29, .union 1953 21), (128, .union 1953 22), (42, .union 1954 7), (92, .union 1954 52), (23, .union 1954 76),
  (157, .union 1956 7), (159, .union 1960 7), (159, .union 1968 7), (54, .union 1984 7), (67, .union 1984 13),
  (149, .union 1984 35), (155, .union 1985 7), (2, .union 1985 69), (20, .union 1986 15), (54, .union 1986 49),
  (83, .union 1986 73), (75, .union 1988 11), (46, .union 1988 14), (36, .union 1988 23), (159, .union 1992 7),
  (159, .union 2000 7), (159, .union 2016 7), (1100, .known 2047), (753, .known 2046), (753, .known 2045),
  (753, .known 2043), (757, .known 2039), (757, .known 2031), (757, .known 2015), (757, .known 1983),
  (2780, .fixed 7 true)]

def sevenTree3Node2 : ShapeUnsat 11 sevenTree3Shape sevenTree3Fix2 :=
  .leaf sevenTree3Combo2 (lpPass_from_elevenFast sevenTree3Shape (shapeKnown 11 sevenTree3Shape) sevenTree3Fix2
    sevenTree3Combo2 sevenTree3Slots sevenTree3Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree3Node2

end UnionClosedBoundary.FiniteMask
