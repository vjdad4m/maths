import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenSingletonAndTriplePeripheralRows4 : ShapeLPCombo 12 := [
  (14, .score 0), (14, .score 1), (6, .score 2), (4, .score 3), (7, .score 4),
  (7, .score 5), (18, .score 7), (28, .score 11), (2, .union 51 15), (56, .union 166 58),
  (42, .union 198 29), (62, .union 201 23), (39, .union 201 198), (13, .union 202 15), (66, .union 202 29),
  (7, .union 203 30), (28, .union 203 58), (64, .union 210 27), (16, .union 210 61), (116, .union 225 58),
  (17, .union 2051 15), (57, .union 2051 23), (178, .union 2051 30), (87, .union 2051 31), (57, .union 2051 39),
  (127, .union 2051 43), (129, .union 2051 45), (46, .union 2051 46), (74, .union 2051 51), (92, .union 2051 53),
  (149, .union 2051 54), (200, .union 2051 57), (50, .union 2051 59), (271, .union 2051 60), (61, .union 2051 61),
  (91, .union 2051 62), (19, .union 2051 135), (37, .union 2051 139), (108, .union 2051 141), (108, .union 2051 142),
  (10, .union 2051 147), (81, .union 2051 149), (81, .union 2051 150), (100, .union 2051 153), (100, .union 2051 154),
  (171, .union 2051 156), (100, .union 2051 169), (100, .union 2051 170), (171, .union 2051 172), (73, .union 2051 177),
  (73, .union 2051 178), (144, .union 2051 180), (163, .union 2051 184), (171, .union 2051 193), (50, .union 2051 195),
  (226, .union 2051 196), (87, .union 2051 197), (12, .union 2051 199), (240, .union 2051 200), (86, .union 2051 202),
  (237, .union 2051 204), (121, .union 2051 205), (121, .union 2051 206), (219, .union 2051 208), (139, .union 2051 209),
  (2, .union 2051 211), (210, .union 2051 212), (88, .union 2051 213), (88, .union 2051 214), (229, .union 2051 216),
  (111, .union 2051 217), (111, .union 2051 218), (198, .union 2051 220), (219, .union 2051 224), (7, .union 2051 225),
  (139, .union 2051 226), (210, .union 2051 228), (88, .union 2051 229), (88, .union 2051 230), (229, .union 2051 232),
  (111, .union 2051 233), (111, .union 2051 234), (198, .union 2051 236), (202, .union 2051 240), (78, .union 2051 241),
  (78, .union 2051 242), (165, .union 2051 244), (188, .union 2051 248), (46, .union 2053 61), (17, .union 2053 225),
  (29, .union 2054 194), (43, .union 2057 210), (44, .union 2058 46), (16, .union 2058 194), (17, .union 2058 210),
  (118, .union 2060 2051), (14, .union 2066 2060), (111, .union 2068 2051), (126, .union 2072 2051), (2, .union 2073 227),
  (1, .union 2073 2051), (19, .union 2074 2051), (15, .union 2076 2073), (8, .union 2081 2061), (56, .union 2082 2076),
  (111, .union 2084 2051), (126, .union 2088 194), (19, .union 2090 2051), (90, .union 2092 2051), (105, .union 2096 2051),
  (63, .union 2100 2051), (26, .union 2104 2051), (33, .union 2180 2051), (48, .union 2184 2051), (27, .union 2192 2051),
  (27, .union 2208 2051), (66, .union 2240 198), (28, .union 2244 2051), (14, .union 2248 2057), (33, .union 2248 2081),
  (5, .union 2256 2051), (15, .union 2256 2081), (20, .union 2272 221), (11, .union 3840 15), (100, .union 3840 29),
  (62, .union 3840 39), (54, .union 3840 55), (26, .union 3840 59), (33, .union 3841 54), (28, .union 3841 62),
  (61, .union 3841 197), (18, .union 3841 2076), (44, .union 3842 27), (2, .union 3842 30), (27, .union 3842 195),
  (55, .union 3842 2104), (12, .union 3842 2240), (118, .union 3844 46), (44, .union 3844 62), (64, .union 3844 2051),
  (18, .union 3845 27), (56, .union 3845 47), (73, .union 3846 2051), (22, .union 3848 30), (80, .union 3848 45),
  (31, .union 3848 47), (10, .union 3848 163), (81, .union 3848 165), (25, .union 3848 166), (35, .union 3849 51),
  (65, .union 3849 201), (11, .union 3850 43), (89, .union 3850 53), (203, .union 3852 2051), (12, .union 3853 2051),
  (12, .union 3854 2051), (198, .union 3856 2051), (19, .union 3856 2089), (41, .union 3857 61), (20, .union 3857 2057),
  (61, .union 3858 15), (19, .union 3859 2061), (27, .union 3859 2062), (164, .union 3860 2051), (190, .union 3864 2051),
  (18, .union 3865 2051), (116, .union 3868 2051), (183, .union 3872 2051), (33, .union 3872 2054), (12, .union 3873 27),
  (1, .union 3873 202), (47, .union 3873 2065), (42, .union 3874 15), (19, .union 3874 2051), (9, .union 3875 2065),
  (42, .union 3875 2066), (164, .union 3876 2051), (190, .union 3880 2051), (116, .union 3884 2051), (151, .union 3888 2051),
  (71, .union 3892 2051), (102, .union 3896 2051), (94, .union 3968 2051), (19, .union 3972 2051), (46, .union 3976 2051),
  (102, .union 4032 2051), (14, .union 4036 2051), (45, .union 4040 2051), (155, .fixed 7 false), (170, .fixed 11 false),
  (225, .fixed 13 false), (225, .fixed 14 false), (149, .fixed 19 false), (204, .fixed 21 false), (204, .fixed 22 false),
  (218, .fixed 25 false), (218, .fixed 26 false), (273, .fixed 28 false), (149, .fixed 35 false), (204, .fixed 37 false),
  (204, .fixed 38 false), (218, .fixed 41 false), (218, .fixed 42 false), (273, .fixed 44 false), (197, .fixed 49 false),
  (197, .fixed 50 false), (252, .fixed 52 false), (267, .fixed 56 false), (71, .fixed 131 false), (126, .fixed 133 false),
  (126, .fixed 134 false), (140, .fixed 137 false), (140, .fixed 138 false), (195, .fixed 140 false), (119, .fixed 145 false),
  (119, .fixed 146 false), (174, .fixed 148 false), (189, .fixed 152 false), (119, .fixed 161 false), (119, .fixed 162 false),
  (174, .fixed 164 false), (189, .fixed 168 false), (168, .fixed 176 false), (11497, .fixed 2051 true), (1100, .known 4031),
  (931, .known 4063), (931, .known 4079), (1000, .known 4087), (953, .known 4091), (771, .known 4093),
  (771, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenSingletonAndTriplePeripheralNode4 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix4 :=
  .leaf cardinalityTwelveSevenSingletonAndTriplePeripheralRows4 (lpPass_from_twelveFast cardinalityTwelveSevenSingletonAndTriplePeripheralShape (shapeKnown 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape) cardinalityTwelveSevenSingletonAndTriplePeripheralFix4
    cardinalityTwelveSevenSingletonAndTriplePeripheralRows4 cardinalityTwelveSevenSingletonAndTriplePeripheralSlots cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenSingletonAndTriplePeripheralNode4
end UnionClosedBoundary.FiniteMask
