import CardinalityElevenSevenTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree3Combo1 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (11, .score 6), (24, .score 7), (107, .union 51 45), (107, .union 90 85),
  (44, .union 92 75), (107, .union 101 60), (44, .union 102 83), (11, .union 102 89), (107, .union 105 71),
  (107, .union 106 57), (72, .union 113 78), (107, .union 120 15), (107, .union 1920 27), (107, .union 1920 108),
  (73, .union 1920 114), (107, .union 1921 99), (20, .union 1921 114), (47, .union 1921 116), (44, .union 1922 46),
  (14, .union 1922 78), (35, .union 1922 113), (107, .union 1923 54), (2, .union 1923 102), (17, .union 1924 92),
  (107, .union 1928 30), (40, .union 1928 39), (73, .union 1928 86), (36, .union 1929 1922), (45, .union 1929 1924),
  (45, .union 1930 1924), (107, .union 1932 77), (67, .union 1936 39), (107, .union 1936 43), (46, .union 1938 92),
  (45, .union 1938 1924), (18, .union 1938 1937), (18, .union 1940 116), (45, .union 1940 1937), (42, .union 1944 116),
  (45, .union 1944 1922), (22, .union 1944 1924), (107, .union 1952 58), (22, .union 1952 78), (45, .union 1952 1930),
  (45, .union 1952 1937), (64, .union 1953 83), (45, .union 1953 1922), (64, .union 1954 53), (45, .union 1954 1936),
  (109, .union 1960 1925), (64, .union 1968 46), (45, .union 1968 1924), (44, .union 1984 53), (35, .union 1984 86),
  (96, .union 1984 89), (45, .union 1984 1940), (64, .union 1985 1926), (45, .union 1985 1956), (45, .union 1986 1926),
  (64, .union 1986 1956), (107, .union 1988 29), (2, .union 1988 102), (49, .union 1992 102), (15, .union 1992 114),
  (45, .union 1992 1921), (107, .union 2000 23), (2, .union 2000 1932), (64, .union 2016 75), (27, .union 2016 1929),
  (18, .union 2016 1930), (1100, .known 2047), (771, .known 2046), (771, .known 2045), (771, .known 2043),
  (771, .known 2039), (771, .known 2031), (771, .known 2015), (771, .known 1983), (171, .fixed 7 false),
  (171, .fixed 11 false), (171, .fixed 13 false), (171, .fixed 14 false), (171, .fixed 19 false), (171, .fixed 21 false),
  (171, .fixed 22 false), (171, .fixed 25 false), (171, .fixed 26 false), (171, .fixed 28 false), (171, .fixed 35 false),
  (171, .fixed 37 false), (171, .fixed 38 false), (171, .fixed 41 false), (171, .fixed 42 false), (171, .fixed 44 false),
  (171, .fixed 49 false), (171, .fixed 50 false), (171, .fixed 52 false), (171, .fixed 56 false), (171, .fixed 67 false),
  (171, .fixed 69 false), (171, .fixed 70 false), (171, .fixed 73 false), (171, .fixed 74 false), (171, .fixed 76 false),
  (171, .fixed 81 false), (171, .fixed 82 false), (171, .fixed 84 false), (171, .fixed 88 false), (171, .fixed 97 false),
  (171, .fixed 98 false), (171, .fixed 100 false), (171, .fixed 104 false), (171, .fixed 112 false)]

def sevenTree3Node1 : ShapeUnsat 11 sevenTree3Shape sevenTree3Fix1 :=
  .leaf sevenTree3Combo1 (lpPass_from_elevenFast sevenTree3Shape (shapeKnown 11 sevenTree3Shape) sevenTree3Fix1
    sevenTree3Combo1 sevenTree3Slots sevenTree3Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree3Node1

end UnionClosedBoundary.FiniteMask
