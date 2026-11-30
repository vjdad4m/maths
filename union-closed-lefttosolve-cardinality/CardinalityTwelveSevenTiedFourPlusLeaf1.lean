import CardinalityTwelveSevenTiedFourPlusSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourPlusRows1 : ShapeLPCombo 12 := [
  (11, .score 0), (8, .score 1), (8, .score 2), (12, .score 3), (8, .score 4),
  (12, .score 5), (12, .score 6), (29, .score 11), (19, .union 53 15), (43, .union 59 15),
  (25, .union 71 46), (27, .union 71 57), (47, .union 75 53), (28, .union 77 58), (23, .union 78 51),
  (7, .union 83 77), (29, .union 85 54), (55, .union 89 86), (12, .union 90 43), (90, .union 99 57),
  (38, .union 101 58), (39, .union 101 75), (43, .union 102 90), (11, .union 105 53), (49, .union 106 45),
  (43, .union 108 51), (51, .union 108 85), (24, .union 114 45), (33, .union 116 23), (35, .union 118 90),
  (25, .union 120 61), (11, .union 120 115), (13, .union 122 15), (17, .union 122 53), (26, .union 124 89),
  (43, .union 2051 103), (19, .union 2051 105), (59, .union 2053 113), (4, .union 2053 124), (24, .union 2054 102),
  (58, .union 2054 113), (14, .union 2057 47), (21, .union 2057 92), (54, .union 2058 114), (24, .union 2060 105),
  (30, .union 2060 110), (63, .union 2065 114), (43, .union 2066 117), (38, .union 2066 118), (82, .union 2068 77),
  (19, .union 2070 101), (32, .union 2072 51), (12, .union 2072 108), (10, .union 2072 120), (35, .union 2081 89),
  (54, .union 2082 116), (54, .union 2084 51), (27, .union 2088 105), (40, .union 2096 85), (15, .union 2096 102),
  (5, .union 2113 39), (30, .union 2113 106), (54, .union 2114 94), (54, .union 2116 116), (27, .union 2120 106),
  (9, .union 2128 31), (2, .union 2128 92), (43, .union 2128 93), (27, .union 2144 99), (155, .union 3968 23),
  (17, .union 3968 27), (104, .union 3968 60), (152, .union 3969 29), (26, .union 3969 45), (76, .union 3970 27),
  (31, .union 3970 39), (31, .union 3970 75), (43, .union 3970 79), (32, .union 3970 85), (74, .union 3971 54),
  (3, .union 3971 86), (176, .union 3972 30), (37, .union 3972 60), (77, .union 3973 31), (118, .union 3974 78),
  (57, .union 3976 39), (105, .union 3976 43), (18, .union 3977 61), (59, .union 3978 86), (59, .union 3980 39),
  (116, .union 3984 46), (27, .union 3984 54), (51, .union 3984 90), (19, .union 3984 94), (57, .union 3985 58),
  (21, .union 3985 101), (86, .union 3986 83), (32, .union 3986 115), (118, .union 3988 92), (59, .union 3992 53),
  (29, .union 4000 47), (46, .union 4000 54), (87, .union 4000 55), (18, .union 4001 15), (59, .union 4002 27),
  (59, .union 4004 15), (59, .union 4016 83), (19, .union 4032 58), (100, .union 4032 71), (43, .union 4032 91),
  (18, .union 4033 45), (59, .union 4034 86), (59, .union 4036 102), (59, .union 4048 120), (213, .fixed 7 false),
  (185, .fixed 11 false), (185, .fixed 13 false), (204, .fixed 14 false), (213, .fixed 19 false), (213, .fixed 21 false),
  (232, .fixed 22 false), (185, .fixed 25 false), (204, .fixed 26 false), (204, .fixed 28 false), (185, .fixed 35 false),
  (185, .fixed 37 false), (204, .fixed 38 false), (158, .fixed 41 false), (177, .fixed 42 false), (177, .fixed 44 false),
  (185, .fixed 49 false), (204, .fixed 50 false), (204, .fixed 52 false), (177, .fixed 56 false), (185, .fixed 67 false),
  (185, .fixed 69 false), (204, .fixed 70 false), (158, .fixed 73 false), (177, .fixed 74 false), (177, .fixed 76 false),
  (185, .fixed 81 false), (204, .fixed 82 false), (204, .fixed 84 false), (177, .fixed 88 false), (158, .fixed 97 false),
  (177, .fixed 98 false), (177, .fixed 100 false), (149, .fixed 104 false), (177, .fixed 112 false), (825, .known 4031),
  (825, .known 4063), (916, .known 4079), (825, .known 4087), (916, .known 4091), (916, .known 4093),
  (853, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedFourPlusNode1 : ShapeUnsat 12 cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusFix1 :=
  .leaf cardinalityTwelveSevenTiedFourPlusRows1 (lpPass_from_twelveFast cardinalityTwelveSevenTiedFourPlusShape (shapeKnown 12 cardinalityTwelveSevenTiedFourPlusShape) cardinalityTwelveSevenTiedFourPlusFix1
    cardinalityTwelveSevenTiedFourPlusRows1 cardinalityTwelveSevenTiedFourPlusSlots cardinalityTwelveSevenTiedFourPlusSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedFourPlusNode1
end UnionClosedBoundary.FiniteMask
