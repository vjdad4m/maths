import CardinalityTwelveEightTiedTriplePeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedTriplePeripheralRows5 : ShapeLPCombo 12 := [
  (16, .score 0), (19, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (6, .score 6), (6, .score 7), (29, .score 11), (4, .union 45 30),
  (29, .union 78 53), (16, .union 79 53), (7, .union 89 62), (43, .union 89 78), (22, .union 90 53),
  (19, .union 93 30), (16, .union 94 47), (4, .union 106 62), (68, .union 106 101), (16, .union 107 30),
  (16, .union 108 31), (16, .union 108 59), (16, .union 108 87), (16, .union 120 92), (17, .union 142 116),
  (16, .union 143 116), (68, .union 170 45), (21, .union 170 54), (16, .union 202 91), (21, .union 206 101),
  (51, .union 209 202), (25, .union 214 213), (16, .union 229 226), (32, .union 232 206), (2, .union 234 108),
  (51, .union 241 186), (76, .union 2051 15), (76, .union 2051 23), (76, .union 2051 27), (192, .union 2051 29),
  (128, .union 2051 30), (76, .union 2051 39), (76, .union 2051 43), (121, .union 2051 45), (168, .union 2051 46),
  (76, .union 2051 51), (125, .union 2051 53), (147, .union 2051 54), (16, .union 2051 55), (192, .union 2051 57),
  (137, .union 2051 58), (244, .union 2051 60), (158, .union 2051 61), (118, .union 2051 62), (76, .union 2051 71),
  (76, .union 2051 75), (192, .union 2051 77), (96, .union 2051 78), (76, .union 2051 83), (192, .union 2051 85),
  (168, .union 2051 86), (143, .union 2051 89), (146, .union 2051 90), (269, .union 2051 92), (139, .union 2051 93),
  (112, .union 2051 94), (76, .union 2051 99), (104, .union 2051 101), (168, .union 2051 102), (16, .union 2051 103),
  (192, .union 2051 105), (96, .union 2051 106), (233, .union 2051 108), (158, .union 2051 109), (129, .union 2051 110),
  (192, .union 2051 113), (157, .union 2051 114), (16, .union 2051 115), (251, .union 2051 116), (158, .union 2051 117),
  (111, .union 2051 118), (269, .union 2051 120), (141, .union 2051 121), (111, .union 2051 122), (286, .union 2051 124),
  (100, .union 2051 125), (69, .union 2051 126), (76, .union 2051 135), (76, .union 2051 139), (192, .union 2051 141),
  (151, .union 2051 142), (76, .union 2051 147), (192, .union 2051 149), (168, .union 2051 150), (192, .union 2051 153),
  (91, .union 2051 154), (16, .union 2051 155), (233, .union 2051 156), (158, .union 2051 157), (129, .union 2051 158),
  (76, .union 2051 163), (182, .union 2051 165), (168, .union 2051 166), (16, .union 2051 167), (192, .union 2051 169),
  (80, .union 2051 170), (16, .union 2051 171), (284, .union 2051 172), (158, .union 2051 173), (78, .union 2051 174),
  (192, .union 2051 177), (149, .union 2051 178), (284, .union 2051 180), (107, .union 2051 181), (129, .union 2051 182),
  (284, .union 2051 184), (158, .union 2051 185), (78, .union 2051 186), (270, .union 2051 188), (100, .union 2051 189),
  (86, .union 2051 190), (76, .union 2051 195), (192, .union 2051 197), (80, .union 2051 198), (16, .union 2051 199),
  (192, .union 2051 201), (80, .union 2051 202), (16, .union 2051 203), (284, .union 2051 204), (158, .union 2051 205),
  (60, .union 2051 206), (104, .union 2051 209), (168, .union 2051 210), (16, .union 2051 211), (284, .union 2051 212),
  (133, .union 2051 213), (103, .union 2051 214), (233, .union 2051 216), (158, .union 2051 217), (129, .union 2051 218),
  (270, .union 2051 220), (100, .union 2051 221), (65, .union 2051 222), (192, .union 2051 225), (80, .union 2051 226),
  (16, .union 2051 227), (255, .union 2051 228), (137, .union 2051 229), (129, .union 2051 230), (253, .union 2051 232),
  (141, .union 2051 233), (127, .union 2051 234), (270, .union 2051 236), (100, .union 2051 237), (98, .union 2051 238),
  (284, .union 2051 240), (107, .union 2051 241), (129, .union 2051 242), (270, .union 2051 244), (100, .union 2051 245),
  (65, .union 2051 246), (270, .union 2051 248), (100, .union 2051 249), (65, .union 2051 250), (233, .union 2051 252),
  (18, .union 2051 253), (42, .union 2053 2051), (23, .union 2054 2051), (42, .union 2057 2051), (23, .union 2058 2051),
  (113, .union 2060 2051), (107, .union 2065 2051), (23, .union 2066 2051), (113, .union 2068 2051), (113, .union 2072 2051),
  (31, .union 2076 58), (46, .union 2076 2051), (42, .union 2081 2051), (23, .union 2082 2051), (113, .union 2084 2051),
  (113, .union 2088 2051), (77, .union 2092 2051), (113, .union 2096 2051), (77, .union 2100 2051), (29, .union 2104 228),
  (37, .union 2104 2051), (18, .union 2108 118), (42, .union 2113 2051), (23, .union 2114 2051), (113, .union 2116 2051),
  (113, .union 2120 2051), (77, .union 2124 2051), (113, .union 2128 2051), (6, .union 2132 229), (6, .union 2132 2051),
  (77, .union 2136 2051), (113, .union 2144 2051), (77, .union 2148 2051), (77, .union 2152 2051), (40, .union 2160 156),
  (37, .union 2160 209), (18, .union 2168 2164), (42, .union 2177 2051), (23, .union 2178 2051), (113, .union 2180 2051),
  (113, .union 2184 2051), (1, .union 2188 30), (3, .union 2188 202), (51, .union 2188 216), (22, .union 2188 2051),
  (113, .union 2192 2051), (20, .union 2196 178), (52, .union 2196 198), (6, .union 2196 2051), (11, .union 2200 114),
  (67, .union 2200 2051), (113, .union 2208 2051), (11, .union 2212 2104), (66, .union 2212 2132), (77, .union 2216 2051),
  (36, .union 2224 198), (16, .union 2224 206), (25, .union 2224 2051), (18, .union 2228 121), (18, .union 2232 122),
  (113, .union 2240 2051), (47, .union 2241 2051), (77, .union 2244 2051), (77, .union 2248 2051), (18, .union 2252 2051),
  (77, .union 2256 2051), (18, .union 2260 181), (77, .union 2272 2051), (18, .union 2276 233), (16, .union 3840 151),
  (55, .union 3840 154), (11, .union 3840 165), (51, .union 3840 174), (16, .union 3840 179), (17, .union 3840 202),
  (73, .union 3840 226), (40, .union 3841 60), (11, .union 3841 156), (18, .union 3841 2220), (18, .union 3841 2264),
  (18, .union 3841 2288), (23, .union 3842 154), (33, .union 3842 181), (18, .union 3842 2280), (215, .union 3844 2051),
  (35, .union 3845 2051), (215, .union 3848 2051), (35, .union 3849 2051), (168, .union 3852 2051), (215, .union 3856 2051),
  (35, .union 3857 2051), (168, .union 3860 2051), (168, .union 3864 2051), (96, .union 3868 2051), (215, .union 3872 2051),
  (35, .union 3873 2051), (168, .union 3876 2051), (168, .union 3880 2051), (96, .union 3884 2051), (168, .union 3888 2051),
  (96, .union 3892 2051), (96, .union 3896 2051), (215, .union 3904 2051), (35, .union 3905 2051), (168, .union 3908 2051),
  (168, .union 3912 2051), (96, .union 3916 2051), (168, .union 3920 2051), (96, .union 3924 2051), (96, .union 3928 2051),
  (168, .union 3936 2051), (96, .union 3940 2051), (96, .union 3944 2051), (96, .union 3952 2051), (215, .union 3968 2051),
  (35, .union 3969 2051), (168, .union 3972 2051), (168, .union 3976 2051), (96, .union 3980 2051), (168, .union 3984 2051),
  (96, .union 3988 2051), (96, .union 3992 2051), (168, .union 4000 2051), (96, .union 4004 2051), (96, .union 4008 2051),
  (96, .union 4016 2051), (168, .union 4032 2051), (96, .union 4036 2051), (96, .union 4040 2051), (96, .union 4048 2051),
  (96, .union 4064 2051), (113, .fixed 7 false), (113, .fixed 11 false), (203, .fixed 13 false), (184, .fixed 14 false),
  (113, .fixed 19 false), (203, .fixed 21 false), (184, .fixed 22 false), (203, .fixed 25 false), (184, .fixed 26 false),
  (274, .fixed 28 false), (113, .fixed 35 false), (203, .fixed 37 false), (184, .fixed 38 false), (203, .fixed 41 false),
  (184, .fixed 42 false), (274, .fixed 44 false), (203, .fixed 49 false), (184, .fixed 50 false), (274, .fixed 52 false),
  (274, .fixed 56 false), (113, .fixed 67 false), (203, .fixed 69 false), (184, .fixed 70 false), (203, .fixed 73 false),
  (184, .fixed 74 false), (274, .fixed 76 false), (203, .fixed 81 false), (184, .fixed 82 false), (274, .fixed 84 false),
  (274, .fixed 88 false), (203, .fixed 97 false), (184, .fixed 98 false), (274, .fixed 100 false), (274, .fixed 104 false),
  (274, .fixed 112 false), (113, .fixed 131 false), (203, .fixed 133 false), (184, .fixed 134 false), (203, .fixed 137 false),
  (184, .fixed 138 false), (274, .fixed 140 false), (203, .fixed 145 false), (184, .fixed 146 false), (274, .fixed 148 false),
  (274, .fixed 152 false), (203, .fixed 161 false), (184, .fixed 162 false), (274, .fixed 164 false), (274, .fixed 168 false),
  (274, .fixed 176 false), (203, .fixed 193 false), (184, .fixed 194 false), (274, .fixed 196 false), (274, .fixed 200 false),
  (274, .fixed 208 false), (274, .fixed 224 false), (27394, .fixed 2051 true), (962, .known 3967), (962, .known 4031),
  (962, .known 4063), (962, .known 4079), (962, .known 4087), (962, .known 4091), (666, .known 4093),
  (728, .known 4094), (1200, .known 4095)]

def cardinalityTwelveEightTiedTriplePeripheralNode5 : ShapeUnsat 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix5 :=
  .leaf cardinalityTwelveEightTiedTriplePeripheralRows5 (lpPass_from_twelveFast cardinalityTwelveEightTiedTriplePeripheralShape (shapeKnown 12 cardinalityTwelveEightTiedTriplePeripheralShape) cardinalityTwelveEightTiedTriplePeripheralFix5
    cardinalityTwelveEightTiedTriplePeripheralRows5 cardinalityTwelveEightTiedTriplePeripheralSlots cardinalityTwelveEightTiedTriplePeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveEightTiedTriplePeripheralNode5
end UnionClosedBoundary.FiniteMask
