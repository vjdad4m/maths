import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenSingletonAndTriplePeripheralRows5 : ShapeLPCombo 12 := [
  (13, .score 0), (13, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (7, .score 5), (27, .score 7), (20, .score 11), (133, .union 131 23), (123, .union 131 30),
  (92, .union 131 31), (99, .union 131 39), (136, .union 131 43), (161, .union 131 45), (13, .union 131 46),
  (80, .union 131 47), (136, .union 131 51), (96, .union 131 53), (79, .union 131 55), (83, .union 131 57),
  (92, .union 131 59), (236, .union 131 60), (163, .union 131 61), (27, .union 133 53), (13, .union 134 58),
  (40, .union 137 57), (118, .union 140 131), (18, .union 142 131), (30, .union 145 29), (58, .union 148 131),
  (53, .union 148 138), (18, .union 150 131), (118, .union 152 131), (17, .union 153 131), (8, .union 154 148),
  (38, .union 156 131), (31, .union 156 137), (43, .union 161 45), (18, .union 161 149), (10, .union 161 156),
  (43, .union 162 46), (28, .union 162 60), (4, .union 164 61), (37, .union 164 131), (16, .union 164 145),
  (61, .union 164 146), (18, .union 165 141), (18, .union 166 138), (61, .union 176 58), (79, .union 180 131),
  (79, .union 184 131), (109, .union 193 46), (93, .union 194 29), (13, .union 194 47), (15, .union 195 172),
  (10, .union 196 23), (13, .union 196 55), (56, .union 196 58), (18, .union 196 178), (49, .union 197 27),
  (27, .union 197 54), (8, .union 198 30), (31, .union 198 57), (18, .union 198 169), (81, .union 200 29),
  (73, .union 201 151), (10, .union 202 15), (57, .union 202 176), (138, .union 204 131), (11, .union 205 131),
  (11, .union 206 131), (73, .union 208 30), (24, .union 208 58), (24, .union 209 39), (53, .union 209 53),
  (10, .union 210 27), (2, .union 210 60), (64, .union 210 172), (138, .union 212 131), (11, .union 213 131),
  (11, .union 214 131), (138, .union 216 131), (11, .union 217 131), (11, .union 218 131), (86, .union 220 131),
  (21, .union 224 39), (28, .union 224 53), (76, .union 224 62), (50, .union 225 58), (17, .union 225 170),
  (9, .union 225 202), (8, .union 226 43), (51, .union 226 57), (18, .union 226 177), (138, .union 228 131),
  (11, .union 229 131), (48, .union 232 15), (11, .union 234 15), (74, .union 236 15), (73, .union 2051 131),
  (121, .union 2053 131), (121, .union 2054 131), (21, .union 2055 131), (121, .union 2057 131), (121, .union 2058 131),
  (21, .union 2059 131), (168, .union 2060 131), (82, .union 2061 131), (82, .union 2062 131), (121, .union 2065 131),
  (121, .union 2066 131), (21, .union 2067 131), (168, .union 2068 131), (82, .union 2069 131), (82, .union 2070 131),
  (168, .union 2072 131), (82, .union 2073 131), (82, .union 2074 131), (143, .union 2076 131), (121, .union 2081 131),
  (121, .union 2082 131), (21, .union 2083 131), (168, .union 2084 131), (82, .union 2085 131), (82, .union 2086 131),
  (168, .union 2088 131), (82, .union 2089 131), (82, .union 2090 131), (143, .union 2092 131), (168, .union 2096 131),
  (82, .union 2097 131), (82, .union 2098 131), (143, .union 2100 131), (143, .union 2104 131), (23, .union 2180 131),
  (23, .union 2184 208), (23, .union 2192 131), (23, .union 2208 131), (69, .union 2240 131), (15, .union 2244 131),
  (15, .union 2248 131), (15, .union 2256 131), (10, .union 3840 154), (105, .union 3840 168), (7, .union 3840 193),
  (89, .union 3840 232), (11, .union 3840 233), (12, .union 3840 236), (86, .union 3840 248), (233, .union 3841 131),
  (77, .union 3842 131), (57, .union 3842 134), (13, .union 3842 168), (86, .union 3842 244), (10, .union 3843 194),
  (83, .union 3843 200), (8, .union 3844 51), (287, .union 3844 131), (13, .union 3844 240), (84, .union 3845 27),
  (4, .union 3845 201), (64, .union 3845 240), (181, .union 3846 131), (2, .union 3847 54), (39, .union 3848 54),
  (91, .union 3848 62), (15, .union 3848 63), (104, .union 3848 131), (37, .union 3848 224), (11, .union 3848 230),
  (11, .union 3848 242), (181, .union 3849 131), (181, .union 3850 131), (2, .union 3851 131), (269, .union 3852 131),
  (104, .union 3853 131), (104, .union 3854 131), (254, .union 3856 131), (43, .union 3856 133), (10, .union 3856 146),
  (39, .union 3857 46), (32, .union 3857 131), (66, .union 3857 196), (44, .union 3857 208), (181, .union 3858 131),
  (2, .union 3859 224), (269, .union 3860 131), (104, .union 3861 131), (104, .union 3862 131), (269, .union 3864 131),
  (104, .union 3865 131), (104, .union 3866 131), (206, .union 3868 131), (285, .union 3872 131), (22, .union 3872 240),
  (136, .union 3873 54), (25, .union 3873 145), (20, .union 3873 198), (181, .union 3874 131), (2, .union 3875 131),
  (269, .union 3876 131), (104, .union 3877 131), (104, .union 3878 131), (269, .union 3880 131), (104, .union 3881 131),
  (104, .union 3882 131), (206, .union 3884 131), (269, .union 3888 131), (104, .union 3889 131), (104, .union 3890 131),
  (206, .union 3892 131), (206, .union 3896 131), (15, .union 3900 2272), (39, .union 3968 240), (11, .union 3968 241),
  (30, .union 3968 3845), (85, .union 4032 131), (168, .fixed 7 false), (168, .fixed 11 false), (216, .fixed 13 false),
  (216, .fixed 14 false), (168, .fixed 19 false), (216, .fixed 21 false), (216, .fixed 22 false), (216, .fixed 25 false),
  (216, .fixed 26 false), (263, .fixed 28 false), (168, .fixed 35 false), (216, .fixed 37 false), (216, .fixed 38 false),
  (216, .fixed 41 false), (216, .fixed 42 false), (263, .fixed 44 false), (216, .fixed 49 false), (216, .fixed 50 false),
  (263, .fixed 52 false), (263, .fixed 56 false), (12810, .fixed 131 true), (1100, .known 4031), (950, .known 4063),
  (950, .known 4079), (950, .known 4087), (950, .known 4091), (794, .known 4093), (794, .known 4094),
  (1200, .known 4095)]

def cardinalityTwelveSevenSingletonAndTriplePeripheralNode5 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix5 :=
  .leaf cardinalityTwelveSevenSingletonAndTriplePeripheralRows5 (lpPass_from_twelveFast cardinalityTwelveSevenSingletonAndTriplePeripheralShape (shapeKnown 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape) cardinalityTwelveSevenSingletonAndTriplePeripheralFix5
    cardinalityTwelveSevenSingletonAndTriplePeripheralRows5 cardinalityTwelveSevenSingletonAndTriplePeripheralSlots cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenSingletonAndTriplePeripheralNode5
end UnionClosedBoundary.FiniteMask
