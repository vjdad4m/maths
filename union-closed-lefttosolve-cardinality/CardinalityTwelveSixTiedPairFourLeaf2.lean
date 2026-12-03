import CardinalityTwelveSixTiedPairFourSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTiedPairFourRows2 : ShapeLPCombo 12 := [
  (156, .score 0), (156, .score 1), (156, .score 2), (75, .score 3), (84, .score 4),
  (75, .score 5), (137, .score 6), (161, .score 8), (893, .union 28 7), (798, .union 44 7),
  (893, .union 52 7), (2120, .union 56 7), (675, .union 193 28), (316, .union 193 44), (894, .union 193 50),
  (704, .union 194 25), (904, .union 194 52), (619, .union 196 49), (593, .union 198 57), (1847, .union 200 7),
  (560, .union 201 35), (231, .union 202 22), (542, .union 202 49), (912, .union 202 60), (646, .union 204 50),
  (546, .union 204 57), (229, .union 205 21), (2, .union 205 41), (231, .union 206 49), (1960, .union 208 7),
  (390, .union 208 14), (200, .union 209 11), (1449, .union 210 41), (10, .union 210 51), (29, .union 211 42),
  (99, .union 213 45), (2338, .union 216 7), (378, .union 217 7), (651, .union 217 38), (223, .union 218 35),
  (685, .union 218 44), (746, .union 220 7), (283, .union 220 194), (1251, .union 224 7), (472, .union 224 13),
  (791, .union 224 14), (231, .union 227 42), (365, .union 228 7), (1094, .union 228 25), (226, .union 228 27),
  (230, .union 229 28), (1, .union 229 52), (231, .union 230 7), (2312, .union 232 7), (34, .union 233 23),
  (765, .union 233 30), (622, .union 234 53), (1018, .union 236 7), (106, .union 236 211), (435, .union 240 7),
  (112, .union 240 15), (213, .union 240 29), (283, .union 240 37), (969, .union 241 7), (60, .union 241 44),
  (1029, .union 242 7), (1029, .union 244 7), (1922, .union 248 7), (195, .union 3840 21), (521, .union 3840 27),
  (551, .union 3840 29), (843, .union 3840 43), (744, .union 3840 45), (413, .union 3840 54), (148, .union 3840 210),
  (136, .union 3840 214), (357, .union 3841 57), (83, .union 3841 204), (1607, .union 3841 212), (465, .union 3841 226),
  (954, .union 3842 195), (1326, .union 3842 196), (231, .union 3842 203), (667, .union 3843 200), (181, .union 3843 201),
  (221, .union 3844 37), (357, .union 3844 60), (639, .union 3844 225), (1294, .union 3844 240), (256, .union 3845 49),
  (592, .union 3845 209), (221, .union 3846 38), (259, .union 3846 50), (247, .union 3846 56), (121, .union 3846 218),
  (2971, .union 3848 7), (434, .union 3848 209), (747, .union 3849 42), (226, .union 3849 60), (361, .union 3849 198),
  (243, .union 3849 209), (326, .union 3849 233), (151, .union 3850 49), (755, .union 3850 51), (352, .union 3850 54),
  (194, .union 3850 201), (454, .union 3850 226), (806, .union 3852 21), (1098, .union 3852 26), (3119, .union 3856 7),
  (87, .union 3856 209), (103, .union 3856 232), (10, .union 3857 42), (61, .union 3857 193), (954, .union 3857 197),
  (767, .union 3857 226), (508, .union 3858 35), (187, .union 3858 42), (50, .union 3858 209), (1046, .union 3858 225),
  (380, .union 3860 13), (110, .union 3860 14), (352, .union 3860 22), (530, .union 3860 26), (419, .union 3860 38),
  (2847, .union 3864 7), (866, .union 3865 7), (866, .union 3866 7), (387, .union 3868 7), (327, .union 3868 42),
  (152, .union 3868 252), (919, .union 3872 7), (438, .union 3872 13), (1230, .union 3872 19), (647, .union 3872 22),
  (171, .union 3872 26), (1904, .union 3873 7), (148, .union 3874 7), (843, .union 3874 46), (411, .union 3874 204),
  (502, .union 3874 234), (408, .union 3876 41), (1496, .union 3876 58), (2960, .union 3880 7), (997, .union 3881 7),
  (845, .union 3882 7), (152, .union 3882 250), (142, .union 3884 53), (751, .union 3884 201), (104, .union 3884 208),
  (2847, .union 3888 7), (715, .union 3889 7), (152, .union 3889 249), (866, .union 3890 7), (539, .union 3892 7),
  (327, .union 3892 42), (2085, .union 3896 7), (3120, .union 4032 7), (1182, .union 4033 7), (266, .union 4034 7),
  (18, .union 4034 27), (786, .union 4034 37), (112, .union 4034 39), (1091, .union 4036 11), (54, .union 4036 194),
  (37, .union 4036 213), (2400, .union 4040 7), (2270, .union 4048 7), (2400, .union 4064 7), (59328, .fixed 7 true),
  (9278, .known 4063), (9078, .known 4079), (9278, .known 4087), (7410, .known 4091), (7410, .known 4093),
  (7410, .known 4094), (12000, .known 4095)]

def cardinalityTwelveSixTiedPairFourNode2 : ShapeUnsat 12 cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourFix2 :=
  .leaf cardinalityTwelveSixTiedPairFourRows2 (lpPass_from_twelveFast cardinalityTwelveSixTiedPairFourShape (shapeKnown 12 cardinalityTwelveSixTiedPairFourShape) cardinalityTwelveSixTiedPairFourFix2
    cardinalityTwelveSixTiedPairFourRows2 cardinalityTwelveSixTiedPairFourSlots cardinalityTwelveSixTiedPairFourSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSixTiedPairFourNode2
end UnionClosedBoundary.FiniteMask
