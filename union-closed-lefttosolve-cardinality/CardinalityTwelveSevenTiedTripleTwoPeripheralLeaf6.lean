import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedTripleTwoPeripheralRows6 : ShapeLPCombo 12 := [
  (9, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (7, .score 5), (7, .score 6), (25, .score 10), (25, .score 11), (3, .union 1031 39),
  (40, .union 1031 45), (26, .union 1031 62), (70, .union 1035 62), (15, .union 1059 29), (1, .union 1059 31),
  (12, .union 1061 103), (1, .union 1062 1039), (32, .union 1065 79), (1, .union 1073 51), (4, .union 1076 53),
  (5, .union 1080 99), (9, .union 1091 99), (54, .union 1091 1061), (11, .union 1093 47), (26, .union 1093 1080),
  (69, .union 1097 39), (20, .union 1105 87), (48, .union 1105 1059), (66, .union 1121 62), (2, .union 1121 1105),
  (8, .union 1123 1116), (4, .union 1124 1073), (68, .union 1124 1074), (26, .union 1130 1093), (20, .union 1132 1116),
  (67, .union 2062 62), (1, .union 2075 1070), (2, .union 2100 53), (41, .union 2100 99), (58, .union 2118 113),
  (16, .union 2118 121), (19, .union 2118 1054), (3, .union 2121 1097), (70, .union 2121 2070), (6, .union 2122 101),
  (17, .union 2122 113), (6, .union 2122 115), (4, .union 2122 1065), (62, .union 2122 1073), (8, .union 2124 23),
  (4, .union 2124 1059), (28, .union 2124 1114), (8, .union 2124 1140), (2, .union 2124 2063), (43, .union 2124 2074),
  (1, .union 2124 2077), (38, .union 2129 1068), (7, .union 2129 1093), (25, .union 2129 2090), (84, .union 2130 105),
  (1, .union 2130 1065), (7, .union 2130 1091), (41, .union 2132 1050), (32, .union 2132 1065), (20, .union 2132 2062),
  (53, .union 2136 43), (23, .union 2136 99), (1, .union 2136 1061), (16, .union 2136 2100), (8, .union 2140 1082),
  (17, .union 2140 1084), (4, .union 2140 2123), (69, .union 2145 29), (1, .union 2145 2129), (2, .union 2153 2125),
  (2, .union 2162 2125), (238, .union 3073 15), (228, .union 3073 23), (237, .union 3073 27), (154, .union 3073 29),
  (259, .union 3073 30), (204, .union 3073 31), (163, .union 3073 39), (183, .union 3073 43), (196, .union 3073 45),
  (257, .union 3073 46), (193, .union 3073 47), (233, .union 3073 51), (228, .union 3073 53), (255, .union 3073 54),
  (201, .union 3073 55), (235, .union 3073 57), (257, .union 3073 58), (203, .union 3073 59), (257, .union 3073 60),
  (203, .union 3073 61), (143, .union 3073 63), (238, .union 3073 71), (239, .union 3073 75), (239, .union 3073 77),
  (260, .union 3073 78), (175, .union 3073 79), (237, .union 3073 83), (237, .union 3073 85), (259, .union 3073 86),
  (185, .union 3073 87), (238, .union 3073 89), (260, .union 3073 90), (206, .union 3073 91), (260, .union 3073 92),
  (206, .union 3073 93), (232, .union 3073 94), (147, .union 3073 95), (158, .union 3073 99), (230, .union 3073 101),
  (257, .union 3073 102), (191, .union 3073 103), (154, .union 3073 105), (259, .union 3073 106), (205, .union 3073 107),
  (259, .union 3073 108), (205, .union 3073 109), (231, .union 3073 110), (146, .union 3073 111), (160, .union 3073 113),
  (257, .union 3073 114), (197, .union 3073 115), (257, .union 3073 116), (203, .union 3073 117), (229, .union 3073 118),
  (143, .union 3073 119), (258, .union 3073 120), (188, .union 3073 121), (230, .union 3073 122), (145, .union 3073 123),
  (230, .union 3073 124), (145, .union 3073 125), (175, .union 3073 126), (58, .union 3073 127), (70, .union 3073 1037),
  (92, .union 3073 1038), (68, .union 3073 1043), (68, .union 3073 1045), (90, .union 3073 1046), (70, .union 3073 1049),
  (50, .union 3073 1050), (91, .union 3073 1052), (7, .union 3073 1054), (88, .union 3073 1062), (90, .union 3073 1066),
  (52, .union 3073 1068), (23, .union 3073 1070), (19, .union 3073 1074), (84, .union 3073 1076), (22, .union 3073 1078),
  (14, .union 3073 1080), (16, .union 3073 1082), (6, .union 3073 1084), (92, .union 3073 1094), (1, .union 3073 1095),
  (93, .union 3073 1098), (2, .union 3073 1099), (93, .union 3073 1100), (2, .union 3073 1101), (28, .union 3073 1102),
  (91, .union 3073 1106), (91, .union 3073 1108), (26, .union 3073 1110), (92, .union 3073 1112), (1, .union 3073 1113),
  (90, .union 3073 1122), (18, .union 3073 1124), (25, .union 3073 1126), (91, .union 3073 1128), (6, .union 3073 1132),
  (89, .union 3073 1136), (24, .union 3073 1138), (16, .union 3073 1140), (25, .union 3073 1144), (70, .union 3073 2055),
  (71, .union 3073 2059), (71, .union 3073 2061), (7, .union 3073 2062), (70, .union 3073 2067), (70, .union 3073 2069),
  (21, .union 3073 2070), (71, .union 3073 2073), (50, .union 3073 2074), (92, .union 3073 2076), (28, .union 3073 2078),
  (68, .union 3073 2083), (68, .union 3073 2085), (90, .union 3073 2086), (70, .union 3073 2089), (66, .union 3073 2090),
  (91, .union 3073 2092), (26, .union 3073 2094), (68, .union 3073 2097), (89, .union 3073 2098), (29, .union 3073 2100),
  (24, .union 3073 2102), (90, .union 3073 2104), (25, .union 3073 2106), (25, .union 3073 2108), (71, .union 3073 2115),
  (71, .union 3073 2117), (2, .union 3073 2119), (30, .union 3073 2126), (1, .union 3073 2131), (1, .union 3073 2133),
  (28, .union 3073 2134), (3, .union 3073 2137), (29, .union 3073 2138), (91, .union 3073 2146), (91, .union 3073 2148),
  (26, .union 3073 2150), (92, .union 3073 2152), (28, .union 3073 2154), (28, .union 3073 2156), (90, .union 3073 2160),
  (23, .union 3073 2162), (25, .union 3073 2164), (27, .union 3073 2168), (44, .union 3968 1080), (194, .union 3976 3073),
  (242, .fixed 7 false), (243, .fixed 11 false), (243, .fixed 13 false), (260, .fixed 14 false), (242, .fixed 19 false),
  (242, .fixed 21 false), (258, .fixed 22 false), (243, .fixed 25 false), (259, .fixed 26 false), (259, .fixed 28 false),
  (241, .fixed 35 false), (241, .fixed 37 false), (257, .fixed 38 false), (242, .fixed 41 false), (258, .fixed 42 false),
  (258, .fixed 44 false), (240, .fixed 49 false), (257, .fixed 50 false), (257, .fixed 52 false), (258, .fixed 56 false),
  (243, .fixed 67 false), (243, .fixed 69 false), (260, .fixed 70 false), (244, .fixed 73 false), (261, .fixed 74 false),
  (261, .fixed 76 false), (243, .fixed 81 false), (259, .fixed 82 false), (259, .fixed 84 false), (260, .fixed 88 false),
  (242, .fixed 97 false), (258, .fixed 98 false), (258, .fixed 100 false), (259, .fixed 104 false), (258, .fixed 112 false),
  (112, .fixed 1027 false), (112, .fixed 1029 false), (128, .fixed 1030 false), (113, .fixed 1033 false), (129, .fixed 1034 false),
  (129, .fixed 1036 false), (111, .fixed 1041 false), (128, .fixed 1042 false), (128, .fixed 1044 false), (129, .fixed 1048 false),
  (110, .fixed 1057 false), (127, .fixed 1058 false), (127, .fixed 1060 false), (128, .fixed 1064 false), (126, .fixed 1072 false),
  (113, .fixed 1089 false), (129, .fixed 1090 false), (129, .fixed 1092 false), (130, .fixed 1096 false), (129, .fixed 1104 false),
  (128, .fixed 1120 false), (113, .fixed 2051 false), (113, .fixed 2053 false), (129, .fixed 2054 false), (114, .fixed 2057 false),
  (130, .fixed 2058 false), (130, .fixed 2060 false), (112, .fixed 2065 false), (129, .fixed 2066 false), (129, .fixed 2068 false),
  (130, .fixed 2072 false), (111, .fixed 2081 false), (128, .fixed 2082 false), (128, .fixed 2084 false), (129, .fixed 2088 false),
  (127, .fixed 2096 false), (114, .fixed 2113 false), (130, .fixed 2114 false), (130, .fixed 2116 false), (131, .fixed 2120 false),
  (130, .fixed 2128 false), (129, .fixed 2144 false), (17747, .fixed 3073 true), (949, .known 4031), (941, .known 4063),
  (944, .known 4079), (949, .known 4087), (945, .known 4091), (945, .known 4093), (891, .known 4094),
  (1200, .known 4095)]

def cardinalityTwelveSevenTiedTripleTwoPeripheralNode6 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix6 :=
  .leaf cardinalityTwelveSevenTiedTripleTwoPeripheralRows6 (lpPass_from_twelveFast cardinalityTwelveSevenTiedTripleTwoPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape) cardinalityTwelveSevenTiedTripleTwoPeripheralFix6
    cardinalityTwelveSevenTiedTripleTwoPeripheralRows6 cardinalityTwelveSevenTiedTripleTwoPeripheralSlots cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedTripleTwoPeripheralNode6
end UnionClosedBoundary.FiniteMask
