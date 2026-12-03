import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedTripleTwoPeripheralRows4 : ShapeLPCombo 12 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (9, .score 4),
  (10, .score 5), (10, .score 6), (15, .score 10), (15, .score 11), (46, .union 57 54),
  (31, .union 58 39), (9, .union 60 31), (78, .union 77 57), (6, .union 79 46), (30, .union 79 53),
  (14, .union 86 61), (41, .union 89 86), (34, .union 90 61), (45, .union 94 93), (8, .union 101 29),
  (23, .union 101 51), (95, .union 101 75), (47, .union 102 83), (58, .union 102 89), (16, .union 103 55),
  (86, .union 105 83), (44, .union 105 86), (61, .union 106 60), (70, .union 106 85), (3, .union 107 62),
  (25, .union 108 86), (8, .union 110 83), (52, .union 3075 120), (52, .union 3077 27), (52, .union 3078 27),
  (52, .union 3081 23), (52, .union 3082 116), (52, .union 3084 39), (62, .union 3089 58), (62, .union 3090 92),
  (62, .union 3092 51), (62, .union 3096 71), (52, .union 3105 30), (26, .union 3106 92), (25, .union 3106 121),
  (3, .union 3108 101), (48, .union 3108 122), (5, .union 3112 23), (10, .union 3112 29), (16, .union 3112 86),
  (21, .union 3112 117), (35, .union 3120 47), (27, .union 3120 71), (6, .union 3137 31), (45, .union 3137 62),
  (52, .union 3138 45), (52, .union 3140 43), (32, .union 3144 23), (19, .union 3144 103), (27, .union 3152 110),
  (35, .union 3152 115), (48, .union 3168 91), (3, .union 3168 93), (78, .union 3968 15), (48, .union 3968 39),
  (30, .union 3968 58), (32, .union 3968 107), (89, .union 3968 116), (79, .union 3969 43), (107, .union 3969 90),
  (79, .union 3970 45), (23, .union 3970 71), (48, .union 3970 87), (36, .union 3970 114), (53, .union 3971 15),
  (41, .union 3972 53), (107, .union 3972 113), (37, .union 3972 114), (53, .union 3973 108), (53, .union 3974 46),
  (56, .union 3976 51), (130, .union 3976 99), (17, .union 3977 58), (35, .union 3977 109), (53, .union 3978 29),
  (53, .union 3980 23), (38, .union 3984 27), (32, .union 3984 31), (47, .union 3984 46), (32, .union 3984 55),
  (48, .union 3984 59), (3, .union 3984 94), (70, .union 3985 53), (70, .union 3986 120), (22, .union 3988 117),
  (48, .union 3988 118), (70, .union 3992 60), (89, .union 4000 30), (25, .union 4000 46), (71, .union 4000 85),
  (53, .union 4001 54), (34, .union 4002 113), (19, .union 4002 120), (53, .union 4004 77), (53, .union 4008 108),
  (18, .union 4016 57), (52, .union 4016 114), (43, .union 4032 54), (130, .union 4032 78), (13, .union 4032 115),
  (18, .union 4033 71), (35, .union 4033 75), (42, .union 4034 89), (11, .union 4034 114), (53, .union 4036 92),
  (5, .union 4040 114), (48, .union 4040 124), (70, .union 4048 29), (25, .union 4064 102), (5, .union 4064 117),
  (23, .union 4064 121), (184, .fixed 7 false), (184, .fixed 11 false), (184, .fixed 13 false), (184, .fixed 14 false),
  (193, .fixed 19 false), (193, .fixed 21 false), (193, .fixed 22 false), (193, .fixed 25 false), (193, .fixed 26 false),
  (193, .fixed 28 false), (184, .fixed 35 false), (184, .fixed 37 false), (184, .fixed 38 false), (184, .fixed 41 false),
  (184, .fixed 42 false), (184, .fixed 44 false), (193, .fixed 49 false), (193, .fixed 50 false), (193, .fixed 52 false),
  (193, .fixed 56 false), (184, .fixed 67 false), (184, .fixed 69 false), (184, .fixed 70 false), (184, .fixed 73 false),
  (184, .fixed 74 false), (184, .fixed 76 false), (193, .fixed 81 false), (193, .fixed 82 false), (193, .fixed 84 false),
  (193, .fixed 88 false), (184, .fixed 97 false), (184, .fixed 98 false), (184, .fixed 100 false), (184, .fixed 104 false),
  (193, .fixed 112 false), (154, .fixed 1027 false), (154, .fixed 1029 false), (154, .fixed 1030 false), (91, .fixed 1031 false),
  (154, .fixed 1033 false), (154, .fixed 1034 false), (91, .fixed 1035 false), (154, .fixed 1036 false), (91, .fixed 1037 false),
  (91, .fixed 1038 false), (162, .fixed 1041 false), (162, .fixed 1042 false), (102, .fixed 1043 false), (162, .fixed 1044 false),
  (102, .fixed 1045 false), (102, .fixed 1046 false), (162, .fixed 1048 false), (102, .fixed 1049 false), (102, .fixed 1050 false),
  (102, .fixed 1052 false), (154, .fixed 1057 false), (154, .fixed 1058 false), (91, .fixed 1059 false), (154, .fixed 1060 false),
  (91, .fixed 1061 false), (91, .fixed 1062 false), (154, .fixed 1064 false), (91, .fixed 1065 false), (91, .fixed 1066 false),
  (91, .fixed 1068 false), (162, .fixed 1072 false), (102, .fixed 1073 false), (102, .fixed 1074 false), (102, .fixed 1076 false),
  (102, .fixed 1080 false), (154, .fixed 1089 false), (154, .fixed 1090 false), (91, .fixed 1091 false), (154, .fixed 1092 false),
  (91, .fixed 1093 false), (91, .fixed 1094 false), (154, .fixed 1096 false), (91, .fixed 1097 false), (91, .fixed 1098 false),
  (91, .fixed 1100 false), (162, .fixed 1104 false), (102, .fixed 1105 false), (102, .fixed 1106 false), (102, .fixed 1108 false),
  (102, .fixed 1112 false), (154, .fixed 1120 false), (91, .fixed 1121 false), (91, .fixed 1122 false), (91, .fixed 1124 false),
  (91, .fixed 1128 false), (102, .fixed 1136 false), (154, .fixed 2051 false), (154, .fixed 2053 false), (154, .fixed 2054 false),
  (91, .fixed 2055 false), (154, .fixed 2057 false), (154, .fixed 2058 false), (91, .fixed 2059 false), (154, .fixed 2060 false),
  (91, .fixed 2061 false), (91, .fixed 2062 false), (162, .fixed 2065 false), (162, .fixed 2066 false), (102, .fixed 2067 false),
  (162, .fixed 2068 false), (102, .fixed 2069 false), (102, .fixed 2070 false), (162, .fixed 2072 false), (102, .fixed 2073 false),
  (102, .fixed 2074 false), (102, .fixed 2076 false), (154, .fixed 2081 false), (154, .fixed 2082 false), (91, .fixed 2083 false),
  (154, .fixed 2084 false), (91, .fixed 2085 false), (91, .fixed 2086 false), (154, .fixed 2088 false), (91, .fixed 2089 false),
  (91, .fixed 2090 false), (91, .fixed 2092 false), (162, .fixed 2096 false), (102, .fixed 2097 false), (102, .fixed 2098 false),
  (102, .fixed 2100 false), (102, .fixed 2104 false), (154, .fixed 2113 false), (154, .fixed 2114 false), (91, .fixed 2115 false),
  (154, .fixed 2116 false), (91, .fixed 2117 false), (91, .fixed 2118 false), (154, .fixed 2120 false), (91, .fixed 2121 false),
  (91, .fixed 2122 false), (91, .fixed 2124 false), (162, .fixed 2128 false), (102, .fixed 2129 false), (102, .fixed 2130 false),
  (102, .fixed 2132 false), (102, .fixed 2136 false), (154, .fixed 2144 false), (91, .fixed 2145 false), (91, .fixed 2146 false),
  (91, .fixed 2148 false), (91, .fixed 2152 false), (102, .fixed 2160 false), (123, .fixed 3073 false), (123, .fixed 3074 false),
  (123, .fixed 3076 false), (123, .fixed 3080 false), (131, .fixed 3088 false), (123, .fixed 3104 false), (123, .fixed 3136 false),
  (864, .known 4031), (864, .known 4063), (891, .known 4079), (864, .known 4087), (864, .known 4091),
  (864, .known 4093), (864, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedTripleTwoPeripheralNode4 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix4 :=
  .leaf cardinalityTwelveSevenTiedTripleTwoPeripheralRows4 (lpPass_from_twelveFast cardinalityTwelveSevenTiedTripleTwoPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape) cardinalityTwelveSevenTiedTripleTwoPeripheralFix4
    cardinalityTwelveSevenTiedTripleTwoPeripheralRows4 cardinalityTwelveSevenTiedTripleTwoPeripheralSlots cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedTripleTwoPeripheralNode4
end UnionClosedBoundary.FiniteMask
