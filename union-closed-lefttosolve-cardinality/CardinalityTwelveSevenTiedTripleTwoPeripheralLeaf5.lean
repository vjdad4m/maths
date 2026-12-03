import CardinalityTwelveSevenTiedTripleTwoPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedTripleTwoPeripheralRows5 : ShapeLPCombo 12 := [
  (13, .score 0), (12, .score 1), (13, .score 2), (8, .score 3), (9, .score 4),
  (8, .score 5), (8, .score 6), (21, .score 10), (7, .score 11), (12, .union 77 53),
  (17, .union 77 57), (8, .union 77 61), (44, .union 91 51), (8, .union 93 61), (3, .union 99 59),
  (18, .union 106 59), (6, .union 109 29), (5, .union 109 92), (23, .union 109 93), (6, .union 110 62),
  (76, .union 1031 15), (74, .union 1031 23), (119, .union 1031 27), (103, .union 1031 29), (70, .union 1031 30),
  (76, .union 1031 39), (56, .union 1031 43), (112, .union 1031 45), (120, .union 1031 46), (76, .union 1031 51),
  (97, .union 1031 53), (119, .union 1031 54), (137, .union 1031 57), (165, .union 1031 58), (154, .union 1031 60),
  (12, .union 1031 62), (76, .union 1031 71), (91, .union 1031 75), (75, .union 1031 77), (122, .union 1031 78),
  (119, .union 1031 83), (109, .union 1031 85), (64, .union 1031 86), (154, .union 1031 89), (165, .union 1031 90),
  (149, .union 1031 92), (54, .union 1031 99), (112, .union 1031 101), (122, .union 1031 102), (157, .union 1031 105),
  (150, .union 1031 106), (157, .union 1031 108), (154, .union 1031 113), (165, .union 1031 114), (44, .union 1031 115),
  (106, .union 1031 116), (200, .union 1031 120), (10, .union 1035 1031), (10, .union 1059 43), (10, .union 1062 122),
  (56, .union 1066 43), (45, .union 1068 1065), (31, .union 1073 117), (10, .union 1074 62), (32, .union 1074 1049),
  (43, .union 1076 1052), (47, .union 1080 107), (10, .union 1097 75), (20, .union 1098 75), (35, .union 1098 1097),
  (31, .union 1106 121), (12, .union 1106 1074), (10, .union 1106 1091), (23, .union 1112 59), (7, .union 1112 1100),
  (43, .union 1112 1108), (3, .union 1121 122), (43, .union 1121 1105), (56, .union 1122 121), (16, .union 1124 1112),
  (2, .union 1128 46), (51, .union 1128 1050), (38, .union 1128 1100), (41, .union 1136 1080), (10, .union 1136 1094),
  (47, .union 1144 1031), (2, .union 2061 1050), (44, .union 2062 118), (3, .union 2063 1031), (56, .union 2075 1095),
  (18, .union 2076 99), (29, .union 2076 2073), (25, .union 2076 2074), (72, .union 2077 1031), (80, .union 2078 1031),
  (49, .union 2085 30), (85, .union 2086 2073), (3, .union 2087 1031), (56, .union 2089 86), (51, .union 2090 2073),
  (72, .union 2090 2083), (131, .union 2091 1031), (51, .union 2092 2074), (46, .union 2093 1031), (59, .union 2094 1031),
  (8, .union 2097 2069), (6, .union 2097 2076), (18, .union 2098 2085), (56, .union 2099 1031), (60, .union 2100 2089),
  (51, .union 2101 1031), (56, .union 2102 1031), (116, .union 2104 2092), (99, .union 2105 1031), (111, .union 2106 1031),
  (215, .union 2108 1031), (49, .union 2115 116), (29, .union 2115 2067), (6, .union 2115 2074), (43, .union 2115 2104),
  (46, .union 2117 99), (8, .union 2117 2089), (3, .union 2119 1031), (45, .union 2121 2067), (44, .union 2121 2089),
  (15, .union 2122 61), (55, .union 2122 2090), (107, .union 2122 2118), (42, .union 2123 1031), (8, .union 2124 1043),
  (12, .union 2124 1073), (31, .union 2124 1136), (51, .union 2124 2070), (46, .union 2125 1081), (166, .union 2126 1031),
  (44, .union 2129 94), (55, .union 2129 122), (66, .union 2129 2124), (119, .union 2130 2061), (51, .union 2130 2100),
  (4, .union 2130 2117), (84, .union 2131 1031), (41, .union 2132 110), (32, .union 2132 122), (6, .union 2132 1136),
  (43, .union 2133 1031), (56, .union 2134 1031), (16, .union 2136 62), (30, .union 2136 1124), (86, .union 2136 2055),
  (78, .union 2136 2121), (177, .union 2137 1031), (111, .union 2138 1031), (17, .union 2140 2123), (93, .union 2145 2074),
  (74, .union 2145 2076), (59, .union 2147 1031), (66, .union 2148 2097), (12, .union 2148 2100), (79, .union 2148 2146),
  (46, .union 2149 1031), (138, .union 2150 1031), (6, .union 2152 2069), (58, .union 2152 2070), (47, .union 2152 2083),
  (54, .union 2152 2085), (47, .union 2152 2086), (146, .union 2153 1031), (169, .union 2154 1031), (102, .union 2156 1031),
  (104, .union 2160 2098), (51, .union 2160 2104), (99, .union 2161 1031), (215, .union 2162 1031), (111, .union 2164 1031),
  (205, .union 2168 1031), (20, .union 3075 2070), (10, .union 3077 2148), (20, .union 3078 2069), (55, .union 3081 2160),
  (13, .union 3082 2083), (55, .union 3084 2067), (52, .union 3089 2098), (63, .union 3090 2117), (52, .union 3092 3082),
  (98, .union 3096 2146), (55, .union 3105 1031), (65, .union 3106 1031), (55, .union 3108 1031), (101, .union 3112 1031),
  (87, .union 3120 124), (11, .union 3120 1049), (18, .union 3128 1031), (55, .union 3137 1031), (65, .union 3138 1031),
  (55, .union 3140 1031), (101, .union 3144 1031), (98, .union 3152 1031), (18, .union 3160 1031), (101, .union 3168 1031),
  (21, .union 3176 1031), (18, .union 3184 1031), (10, .union 3968 1038), (132, .union 3968 2059), (41, .union 3968 2100),
  (24, .union 3968 2118), (86, .union 3968 2132), (68, .union 3969 1031), (84, .union 3969 2069), (12, .union 3969 2076),
  (8, .union 3970 1046), (88, .union 3970 2062), (84, .union 3970 2097), (165, .union 3972 1031), (230, .union 3976 1031),
  (59, .union 3977 1031), (76, .union 3978 1031), (59, .union 3980 1031), (227, .union 3984 1031), (54, .union 3985 1031),
  (71, .union 3986 1031), (54, .union 3988 1031), (130, .union 3992 1031), (230, .union 4000 1031), (59, .union 4001 1031),
  (76, .union 4002 1031), (59, .union 4004 1031), (134, .union 4008 1031), (130, .union 4016 1031), (230, .union 4032 1031),
  (59, .union 4033 1031), (76, .union 4034 1031), (59, .union 4036 1031), (134, .union 4040 1031), (130, .union 4048 1031),
  (134, .union 4064 1031), (5, .union 4072 2115), (128, .fixed 7 false), (164, .fixed 11 false), (156, .fixed 13 false),
  (164, .fixed 14 false), (162, .fixed 19 false), (154, .fixed 21 false), (162, .fixed 22 false), (189, .fixed 25 false),
  (197, .fixed 26 false), (189, .fixed 28 false), (164, .fixed 35 false), (156, .fixed 37 false), (164, .fixed 38 false),
  (191, .fixed 41 false), (199, .fixed 42 false), (191, .fixed 44 false), (189, .fixed 49 false), (197, .fixed 50 false),
  (189, .fixed 52 false), (224, .fixed 56 false), (164, .fixed 67 false), (156, .fixed 69 false), (164, .fixed 70 false),
  (191, .fixed 73 false), (199, .fixed 74 false), (191, .fixed 76 false), (189, .fixed 81 false), (197, .fixed 82 false),
  (189, .fixed 84 false), (224, .fixed 88 false), (191, .fixed 97 false), (199, .fixed 98 false), (191, .fixed 100 false),
  (227, .fixed 104 false), (224, .fixed 112 false), (77, .fixed 1027 false), (69, .fixed 1029 false), (77, .fixed 1030 false),
  (10681, .fixed 1031 true), (104, .fixed 1033 false), (112, .fixed 1034 false), (104, .fixed 1036 false), (102, .fixed 1041 false),
  (110, .fixed 1042 false), (102, .fixed 1044 false), (138, .fixed 1048 false), (104, .fixed 1057 false), (112, .fixed 1058 false),
  (104, .fixed 1060 false), (140, .fixed 1064 false), (138, .fixed 1072 false), (104, .fixed 1089 false), (112, .fixed 1090 false),
  (104, .fixed 1092 false), (140, .fixed 1096 false), (138, .fixed 1104 false), (140, .fixed 1120 false), (171, .fixed 2051 false),
  (163, .fixed 2053 false), (171, .fixed 2054 false), (199, .fixed 2057 false), (207, .fixed 2058 false), (199, .fixed 2060 false),
  (197, .fixed 2065 false), (205, .fixed 2066 false), (197, .fixed 2068 false), (232, .fixed 2072 false), (199, .fixed 2081 false),
  (207, .fixed 2082 false), (199, .fixed 2084 false), (234, .fixed 2088 false), (232, .fixed 2096 false), (199, .fixed 2113 false),
  (207, .fixed 2114 false), (199, .fixed 2116 false), (234, .fixed 2120 false), (232, .fixed 2128 false), (234, .fixed 2144 false),
  (112, .fixed 3073 false), (120, .fixed 3074 false), (112, .fixed 3076 false), (147, .fixed 3080 false), (145, .fixed 3088 false),
  (147, .fixed 3104 false), (147, .fixed 3136 false), (910, .known 4031), (910, .known 4063), (903, .known 4079),
  (910, .known 4087), (794, .known 4091), (820, .known 4093), (794, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedTripleTwoPeripheralNode5 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix5 :=
  .leaf cardinalityTwelveSevenTiedTripleTwoPeripheralRows5 (lpPass_from_twelveFast cardinalityTwelveSevenTiedTripleTwoPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape) cardinalityTwelveSevenTiedTripleTwoPeripheralFix5
    cardinalityTwelveSevenTiedTripleTwoPeripheralRows5 cardinalityTwelveSevenTiedTripleTwoPeripheralSlots cardinalityTwelveSevenTiedTripleTwoPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedTripleTwoPeripheralNode5
end UnionClosedBoundary.FiniteMask
