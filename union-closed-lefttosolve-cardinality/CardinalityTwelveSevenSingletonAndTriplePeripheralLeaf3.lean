import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenSingletonAndTriplePeripheralRows3 : ShapeLPCombo 12 := [
  (86, .score 0), (86, .score 1), (86, .score 2), (86, .score 3), (86, .score 4),
  (86, .score 5), (215, .score 7), (271, .score 11), (132, .union 135 23), (606, .union 135 30),
  (403, .union 139 23), (218, .union 139 46), (157, .union 141 23), (199, .union 141 47), (132, .union 141 139),
  (56, .union 142 30), (466, .union 142 39), (232, .union 142 51), (132, .union 147 27), (621, .union 147 53),
  (621, .union 149 54), (132, .union 149 141), (132, .union 150 54), (545, .union 150 57), (552, .union 153 47),
  (202, .union 153 58), (196, .union 154 23), (349, .union 154 46), (132, .union 154 58), (77, .union 154 150),
  (132, .union 156 60), (621, .union 156 61), (132, .union 163 43), (505, .union 163 61), (477, .union 165 15),
  (132, .union 165 141), (117, .union 165 163), (461, .union 166 60), (277, .union 166 63), (16, .union 166 135),
  (132, .union 170 46), (69, .union 170 61), (552, .union 170 62), (754, .union 172 55), (132, .union 177 51),
  (132, .union 177 53), (132, .union 177 57), (290, .union 177 60), (754, .union 178 169), (119, .union 180 23),
  (450, .union 180 29), (406, .union 184 43), (247, .union 193 27), (967, .union 193 46), (230, .union 194 45),
  (206, .union 194 62), (614, .union 196 58), (144, .union 197 51), (990, .union 197 57), (133, .union 198 27),
  (348, .union 198 184), (247, .union 200 45), (247, .union 200 57), (33, .union 202 51), (928, .union 202 53),
  (6, .union 203 59), (247, .union 203 197), (329, .union 209 43), (13, .union 209 61), (247, .union 209 198),
  (204, .union 210 47), (941, .union 212 51), (171, .union 212 203), (247, .union 212 206), (564, .union 213 202),
  (779, .union 214 201), (1279, .union 216 59), (165, .union 217 212), (82, .union 220 205), (247, .union 224 46),
  (247, .union 224 58), (247, .union 225 39), (312, .union 225 206), (247, .union 226 209), (480, .union 226 220),
  (532, .union 227 55), (247, .union 227 200), (31, .union 227 214), (139, .union 228 203), (247, .union 228 210),
  (645, .union 228 217), (247, .union 228 220), (247, .union 229 208), (639, .union 232 23), (268, .union 233 23),
  (542, .union 233 30), (810, .union 236 27), (246, .union 2055 194), (246, .union 2059 213), (246, .union 2061 203),
  (246, .union 2062 206), (246, .union 2067 229), (36, .union 2069 205), (210, .union 2069 234), (246, .union 2070 194),
  (246, .union 2073 228), (246, .union 2074 225), (180, .union 2076 58), (67, .union 2076 177), (246, .union 2083 216),
  (246, .union 2085 58), (246, .union 2086 199), (246, .union 2089 210), (185, .union 2090 180), (61, .union 2090 230),
  (246, .union 2092 196), (246, .union 2097 208), (246, .union 2098 199), (246, .union 2100 205), (246, .union 2104 230),
  (600, .union 2240 234), (1360, .union 3840 15), (1200, .union 3840 39), (591, .union 3841 27), (1437, .union 3841 29),
  (48, .union 3841 193), (236, .union 3842 196), (204, .union 3842 199), (688, .union 3842 209), (797, .union 3842 226),
  (150, .union 3842 232), (1078, .union 3843 200), (169, .union 3843 208), (232, .union 3844 53), (1160, .union 3844 54),
  (405, .union 3844 193), (278, .union 3844 204), (1046, .union 3845 43), (201, .union 3845 240), (511, .union 3846 224),
  (736, .union 3846 232), (77, .union 3847 15), (639, .union 3848 30), (1437, .union 3848 45), (528, .union 3849 62),
  (720, .union 3849 198), (1247, .union 3850 195), (77, .union 3851 196), (432, .union 3852 51), (816, .union 3852 194),
  (77, .union 3853 60), (77, .union 3854 208), (1195, .union 3856 31), (309, .union 3856 201), (571, .union 3856 208),
  (437, .union 3857 242), (810, .union 3857 248), (27, .union 3858 29), (91, .union 3858 31), (37, .union 3858 63),
  (27, .union 3858 165), (278, .union 3858 195), (68, .union 3858 197), (720, .union 3858 225), (77, .union 3859 196),
  (31, .union 3860 210), (810, .union 3860 211), (406, .union 3860 241), (77, .union 3861 224), (77, .union 3862 224),
  (1247, .union 3864 204), (77, .union 3865 197), (72, .union 3866 30), (5, .union 3866 206), (77, .union 3868 240),
  (330, .union 3872 47), (446, .union 3872 205), (796, .union 3872 210), (503, .union 3872 230), (293, .union 3873 58),
  (954, .union 3873 60), (64, .union 3874 241), (373, .union 3874 242), (810, .union 3874 244), (77, .union 3875 61),
  (1247, .union 3876 240), (77, .union 3877 194), (77, .union 3878 198), (437, .union 3880 201), (810, .union 3880 218),
  (77, .union 3881 208), (77, .union 3882 193), (77, .union 3884 193), (510, .union 3888 208), (738, .union 3888 224),
  (77, .union 3889 196), (77, .union 3890 193), (77, .union 3892 200), (77, .union 3896 194), (317, .union 3968 229),
  (340, .union 3968 241), (571, .union 4032 196), (114, .union 4032 199), (2200, .fixed 7 false), (2200, .fixed 11 false),
  (2200, .fixed 13 false), (2200, .fixed 14 false), (2200, .fixed 19 false), (2200, .fixed 21 false), (2200, .fixed 22 false),
  (2200, .fixed 25 false), (2200, .fixed 26 false), (2200, .fixed 28 false), (2200, .fixed 35 false), (2200, .fixed 37 false),
  (2200, .fixed 38 false), (2200, .fixed 41 false), (2200, .fixed 42 false), (2200, .fixed 44 false), (2200, .fixed 49 false),
  (2200, .fixed 50 false), (2200, .fixed 52 false), (2200, .fixed 56 false), (1298, .fixed 131 false), (1298, .fixed 133 false),
  (1298, .fixed 134 false), (1298, .fixed 137 false), (1298, .fixed 138 false), (1298, .fixed 140 false), (1298, .fixed 145 false),
  (1298, .fixed 146 false), (1298, .fixed 148 false), (1298, .fixed 152 false), (1298, .fixed 161 false), (1298, .fixed 162 false),
  (1298, .fixed 164 false), (1298, .fixed 168 false), (1298, .fixed 176 false), (902, .fixed 2051 false), (902, .fixed 2053 false),
  (902, .fixed 2054 false), (902, .fixed 2057 false), (902, .fixed 2058 false), (902, .fixed 2060 false), (902, .fixed 2065 false),
  (902, .fixed 2066 false), (902, .fixed 2068 false), (902, .fixed 2072 false), (902, .fixed 2081 false), (902, .fixed 2082 false),
  (902, .fixed 2084 false), (902, .fixed 2088 false), (902, .fixed 2096 false), (11000, .known 4031), (9029, .known 4063),
  (9029, .known 4079), (9029, .known 4087), (9029, .known 4091), (9029, .known 4093), (9029, .known 4094),
  (12000, .known 4095)]

def cardinalityTwelveSevenSingletonAndTriplePeripheralNode3 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix3 :=
  .leaf cardinalityTwelveSevenSingletonAndTriplePeripheralRows3 (lpPass_from_twelveFast cardinalityTwelveSevenSingletonAndTriplePeripheralShape (shapeKnown 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape) cardinalityTwelveSevenSingletonAndTriplePeripheralFix3
    cardinalityTwelveSevenSingletonAndTriplePeripheralRows3 cardinalityTwelveSevenSingletonAndTriplePeripheralSlots cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenSingletonAndTriplePeripheralNode3
end UnionClosedBoundary.FiniteMask
