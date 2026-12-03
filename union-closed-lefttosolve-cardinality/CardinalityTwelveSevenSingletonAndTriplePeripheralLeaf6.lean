import CardinalityTwelveSevenSingletonAndTriplePeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenSingletonAndTriplePeripheralRows6 : ShapeLPCombo 12 := [
  (158, .score 0), (158, .score 1), (158, .score 2), (64, .score 3), (64, .score 4),
  (64, .score 5), (155, .score 7), (179, .score 11), (626, .union 28 7), (626, .union 53 7),
  (2335, .union 56 7), (190, .union 131 49), (283, .union 133 25), (421, .union 133 41), (2, .union 133 56),
  (656, .union 134 7), (592, .union 137 35), (157, .union 137 54), (35, .union 137 57), (132, .union 137 60),
  (245, .union 138 7), (592, .union 138 46), (1190, .union 140 7), (186, .union 141 7), (186, .union 142 56),
  (260, .union 145 7), (401, .union 145 35), (366, .union 145 37), (859, .union 146 41), (502, .union 146 60),
  (1361, .union 148 7), (186, .union 149 61), (186, .union 150 58), (1537, .union 152 7), (388, .union 152 37),
  (85, .union 152 62), (278, .union 153 7), (592, .union 153 19), (158, .union 153 39), (1028, .union 154 7),
  (592, .union 156 14), (309, .union 156 29), (260, .union 161 7), (225, .union 161 21), (259, .union 161 29),
  (446, .union 161 30), (171, .union 161 140), (592, .union 162 22), (186, .union 163 57), (1361, .union 164 7),
  (186, .union 165 57), (186, .union 166 59), (2016, .union 168 7), (117, .union 169 26), (235, .union 169 53),
  (827, .union 170 7), (201, .union 170 25), (44, .union 172 49), (1815, .union 176 7), (201, .union 176 27),
  (1028, .union 177 7), (63, .union 178 11), (158, .union 178 15), (554, .union 178 30), (113, .union 178 46),
  (195, .union 180 25), (1870, .union 184 7), (473, .union 185 7), (438, .union 186 7), (438, .union 188 7),
  (425, .union 193 42), (790, .union 193 50), (143, .union 194 25), (790, .union 194 44), (790, .union 194 52),
  (765, .union 195 57), (1811, .union 196 7), (115, .union 197 44), (584, .union 197 60), (91, .union 198 26),
  (50, .union 198 60), (126, .union 199 56), (1891, .union 200 7), (576, .union 200 50), (173, .union 201 50),
  (473, .union 202 28), (365, .union 202 43), (139, .union 204 53), (218, .union 204 61), (560, .union 204 169),
  (116, .union 205 7), (2007, .union 208 7), (240, .union 208 37), (220, .union 208 44), (590, .union 209 11),
  (76, .union 209 13), (102, .union 209 59), (598, .union 212 25), (116, .union 213 29), (116, .union 214 59),
  (2449, .union 216 7), (908, .union 217 7), (237, .union 217 50), (984, .union 218 172), (57, .union 218 211),
  (920, .union 220 42), (226, .union 220 210), (2007, .union 224 7), (460, .union 224 21), (342, .union 225 28),
  (91, .union 225 52), (677, .union 226 27), (671, .union 228 57), (116, .union 229 169), (2449, .union 232 7),
  (158, .union 233 23), (908, .union 234 7), (2449, .union 240 7), (908, .union 241 7), (317, .union 242 29),
  (2174, .union 248 7), (426, .union 249 7), (1002, .union 250 7), (646, .union 252 7), (191, .union 2051 138),
  (292, .union 2051 210), (540, .union 2053 7), (418, .union 2054 7), (6, .union 2054 152), (116, .union 2054 203),
  (88, .union 2055 194), (1195, .union 2057 7), (687, .union 2058 7), (261, .union 2058 52), (246, .union 2058 204),
  (853, .union 2060 26), (342, .union 2060 42), (39, .union 2065 27), (345, .union 2065 37), (39, .union 2065 209),
  (644, .union 2065 210), (688, .union 2066 7), (506, .union 2066 49), (1194, .union 2068 7), (1, .union 2068 50),
  (1850, .union 2072 7), (814, .union 2073 7), (686, .union 2074 11), (128, .union 2074 2065), (487, .union 2076 7),
  (327, .union 2076 13), (1195, .union 2081 7), (343, .union 2082 28), (852, .union 2082 52), (687, .union 2084 7),
  (507, .union 2084 49), (1850, .union 2088 7), (487, .union 2089 7), (73, .union 2089 28), (254, .union 2089 193),
  (511, .union 2090 14), (303, .union 2090 244), (814, .union 2092 7), (1850, .union 2096 7), (346, .union 2097 35),
  (237, .union 2097 234), (231, .union 2097 236), (487, .union 2098 7), (327, .union 2098 43), (814, .union 2100 7),
  (1656, .union 2104 7), (176, .union 2105 7), (176, .union 2106 7), (176, .union 2108 7), (561, .union 2177 7),
  (561, .union 2178 7), (561, .union 2180 7), (1216, .union 2184 7), (1216, .union 2192 7), (842, .union 2200 7),
  (1216, .union 2208 7), (842, .union 2216 7), (842, .union 2224 7), (1667, .union 2240 7), (579, .union 2241 7),
  (579, .union 2242 7), (579, .union 2244 7), (1421, .union 2248 7), (1421, .union 2256 7), (918, .union 2264 7),
  (1421, .union 2272 7), (918, .union 2280 7), (918, .union 2288 7), (1000, .union 3840 45), (333, .union 3840 138),
  (333, .union 3840 145), (66, .union 3840 197), (772, .union 3840 199), (444, .union 3840 204), (444, .union 3840 209),
  (1476, .union 3841 7), (196, .union 3841 44), (627, .union 3841 51), (323, .union 3842 19), (746, .union 3842 49),
  (987, .union 3842 233), (243, .union 3842 236), (574, .union 3843 25), (1656, .union 3844 58), (411, .union 3844 225),
  (116, .union 3844 227), (116, .union 3844 230), (574, .union 3845 60), (307, .union 3846 7), (267, .union 3846 226),
  (3181, .union 3848 7), (84, .union 3848 27), (64, .union 3848 62), (654, .union 3849 21), (127, .union 3849 156),
  (1008, .union 3849 212), (1434, .union 3850 201), (356, .union 3850 209), (373, .union 3852 51), (116, .union 3852 206),
  (763, .union 3852 225), (538, .union 3852 236), (715, .union 3856 41), (295, .union 3856 46), (515, .union 3856 131),
  (186, .union 3856 139), (444, .union 3856 210), (936, .union 3856 228), (237, .union 3856 241), (1790, .union 3857 7),
  (1391, .union 3858 7), (342, .union 3858 193), (57, .union 3858 2051), (936, .union 3860 13), (669, .union 3860 63),
  (185, .union 3860 242), (2699, .union 3864 7), (308, .union 3864 43), (91, .union 3865 7), (933, .union 3865 26),
  (1024, .union 3866 7), (1024, .union 3868 7), (237, .union 3872 14), (748, .union 3872 22), (445, .union 3872 137),
  (186, .union 3872 147), (768, .union 3872 202), (103, .union 3872 218), (842, .union 3872 244), (957, .union 3873 7),
  (833, .union 3873 180), (947, .union 3874 7), (843, .union 3874 54), (1277, .union 3876 7), (380, .union 3876 38),
  (134, .union 3876 236), (1765, .union 3880 7), (624, .union 3880 198), (617, .union 3880 242), (1024, .union 3881 7),
  (1024, .union 3882 7), (1024, .union 3884 7), (3007, .union 3888 7), (806, .union 3889 7), (217, .union 3889 50),
  (1024, .union 3890 7), (255, .union 3892 62), (769, .union 3892 162), (2427, .union 3896 7), (715, .union 3897 7),
  (2333, .union 3968 7), (1158, .union 3969 7), (614, .union 3970 7), (614, .union 3972 7), (1830, .union 3976 7),
  (1830, .union 3984 7), (1070, .union 3992 7), (1830, .union 4000 7), (1070, .union 4008 7), (1070, .union 4016 7),
  (2667, .union 4032 7), (632, .union 4033 7), (632, .union 4034 7), (632, .union 4036 7), (2035, .union 4040 7),
  (2035, .union 4048 7), (424, .union 4056 19), (58, .union 4056 211), (663, .union 4056 226), (2035, .union 4064 7),
  (137, .union 4072 28), (959, .union 4072 38), (50, .union 4072 134), (308, .union 4080 42), (673, .union 4080 44),
  (139, .union 4080 178), (26, .union 4080 242), (131909, .fixed 7 true), (11000, .known 4031), (9520, .known 4063),
  (9520, .known 4079), (9520, .known 4087), (7368, .known 4091), (7368, .known 4093), (7368, .known 4094),
  (12000, .known 4095)]

def cardinalityTwelveSevenSingletonAndTriplePeripheralNode6 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix6 :=
  .leaf cardinalityTwelveSevenSingletonAndTriplePeripheralRows6 (lpPass_from_twelveFast cardinalityTwelveSevenSingletonAndTriplePeripheralShape (shapeKnown 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape) cardinalityTwelveSevenSingletonAndTriplePeripheralFix6
    cardinalityTwelveSevenSingletonAndTriplePeripheralRows6 cardinalityTwelveSevenSingletonAndTriplePeripheralSlots cardinalityTwelveSevenSingletonAndTriplePeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenSingletonAndTriplePeripheralNode6
end UnionClosedBoundary.FiniteMask
