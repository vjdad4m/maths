import CardinalityTwelveEightTiedFourSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedFourRows3 : ShapeLPCombo 12 := [
  (134, .score 0), (134, .score 1), (134, .score 2), (134, .score 3), (69, .score 4),
  (69, .score 5), (69, .score 6), (64, .score 7), (194, .score 8), (650, .union 30 15),
  (650, .union 46 15), (1299, .union 51 15), (67, .union 55 15), (386, .union 57 15), (78, .union 77 57),
  (650, .union 78 15), (401, .union 89 15), (1352, .union 92 15), (1352, .union 102 15), (62, .union 105 85),
  (401, .union 106 15), (390, .union 106 60), (14, .union 106 83), (765, .union 108 29), (4, .union 108 86),
  (555, .union 113 27), (1192, .union 114 15), (336, .union 114 105), (52, .union 116 51), (1938, .union 120 15),
  (804, .union 135 57), (804, .union 139 86), (804, .union 141 83), (72, .union 142 77), (732, .union 142 85),
  (138, .union 147 58), (1253, .union 147 101), (554, .union 149 58), (838, .union 149 105), (188, .union 150 15),
  (115, .union 150 78), (50, .union 150 89), (116, .union 151 15), (1391, .union 153 15), (557, .union 154 85),
  (834, .union 154 116), (116, .union 155 58), (2, .union 156 43), (765, .union 156 45), (83, .union 156 57),
  (542, .union 156 86), (116, .union 157 105), (20, .union 158 53), (116, .union 174 60), (210, .union 177 27),
  (848, .union 177 54), (115, .union 178 46), (765, .union 184 39), (384, .union 184 43), (115, .union 188 30),
  (502, .union 188 58), (67, .union 188 59), (364, .union 195 89), (283, .union 197 170), (469, .union 198 163),
  (116, .union 199 15), (1391, .union 201 15), (417, .union 202 83), (67, .union 202 91), (67, .union 204 61),
  (687, .union 204 163), (15, .union 204 166), (622, .union 204 185), (116, .union 205 83), (116, .union 206 15),
  (211, .union 210 185), (379, .union 211 43), (101, .union 212 179), (443, .union 216 117), (1, .union 217 86),
  (833, .union 218 180), (615, .union 225 77), (166, .union 225 108), (848, .union 225 202), (341, .union 226 117),
  (296, .union 226 213), (739, .union 227 121), (94, .union 227 182), (67, .union 228 103), (67, .union 228 110),
  (116, .union 228 171), (312, .union 228 195), (67, .union 229 109), (1978, .union 232 15), (36, .union 233 179),
  (721, .union 233 186), (67, .union 234 62), (766, .union 234 198), (1556, .union 240 15), (676, .union 241 15),
  (1277, .union 244 15), (1199, .union 248 15), (351, .union 248 230), (2400, .union 3840 15), (857, .union 3840 99),
  (846, .union 3841 60), (833, .union 3841 181), (717, .union 3841 240), (1331, .union 3842 53), (281, .union 3842 99),
  (785, .union 3842 115), (67, .union 3843 87), (537, .union 3843 89), (45, .union 3843 197), (350, .union 3843 225),
  (1352, .union 3844 90), (67, .union 3844 107), (116, .union 3844 173), (862, .union 3844 209), (742, .union 3845 178),
  (258, .union 3845 241), (256, .union 3846 122), (744, .union 3846 180), (785, .union 3848 118), (235, .union 3848 163),
  (1377, .union 3848 166), (1000, .union 3849 169), (765, .union 3850 75), (67, .union 3850 94), (168, .union 3850 220),
  (1000, .union 3852 15), (3114, .union 3856 15), (204, .union 3857 15), (1370, .union 3857 228), (273, .union 3857 244),
  (42, .union 3858 58), (67, .union 3858 93), (829, .union 3858 184), (909, .union 3858 209), (46, .union 3859 180),
  (322, .union 3860 165), (1121, .union 3860 178), (405, .union 3860 220), (46, .union 3861 220), (46, .union 3862 195),
  (1848, .union 3864 15), (46, .union 3865 212), (46, .union 3866 210), (46, .union 3868 216), (3005, .union 3872 15),
  (108, .union 3872 169), (504, .union 3873 54), (1255, .union 3873 210), (14, .union 3873 241), (529, .union 3874 122),
  (1068, .union 3874 172), (251, .union 3874 212), (46, .union 3875 99), (1848, .union 3876 15), (46, .union 3877 165),
  (46, .union 3878 214), (267, .union 3880 15), (1581, .union 3880 212), (46, .union 3881 202), (46, .union 3882 188),
  (46, .union 3884 15), (2695, .union 3888 15), (1024, .union 3889 15), (1024, .union 3890 165), (116, .union 3892 167),
  (582, .union 3892 182), (326, .union 3892 226), (236, .union 3896 172), (603, .union 3896 241), (185, .union 3896 242),
  (3114, .union 3904 15), (1848, .union 3905 15), (785, .union 3906 124), (1063, .union 3906 197), (46, .union 3907 15),
  (158, .union 3908 15), (1443, .union 3908 216), (246, .union 3908 240), (46, .union 3909 216), (46, .union 3910 240),
  (1015, .union 3912 226), (833, .union 3912 236), (46, .union 3913 121), (46, .union 3914 230), (46, .union 3916 228),
  (2695, .union 3920 15), (1024, .union 3921 15), (1024, .union 3922 15), (921, .union 3924 177), (103, .union 3924 188),
  (355, .union 3928 180), (454, .union 3928 211), (215, .union 3928 220), (2695, .union 3936 15), (1024, .union 3937 15),
  (1024, .union 3938 15), (1024, .union 3940 15), (1024, .union 3944 15), (765, .union 3952 23), (417, .union 3952 108),
  (75, .union 3952 114), (670, .union 3952 195), (75, .union 3952 3873), (3162, .union 3968 15), (146, .union 3969 113),
  (927, .union 3969 150), (833, .union 3969 217), (1022, .union 3970 15), (95, .union 3970 158), (787, .union 3970 214),
  (112, .union 3971 150), (749, .union 3972 113), (336, .union 3972 114), (207, .union 3972 209), (537, .union 3972 213),
  (76, .union 3972 233), (112, .union 3973 15), (112, .union 3974 186), (673, .union 3976 15), (466, .union 3976 210),
  (766, .union 3976 229), (98, .union 3977 101), (14, .union 3977 202), (112, .union 3978 15), (112, .union 3980 230),
  (2753, .union 3984 15), (1090, .union 3985 15), (1090, .union 3986 15), (1090, .union 3988 15), (1090, .union 3992 15),
  (2753, .union 4000 15), (1090, .union 4001 15), (1090, .union 4002 15), (1090, .union 4004 15), (1090, .union 4008 15),
  (546, .union 4016 106), (157, .union 4016 182), (1365, .union 4016 242), (2753, .union 4032 15), (1090, .union 4033 15),
  (1090, .union 4034 15), (1090, .union 4036 15), (1090, .union 4040 15), (168, .union 4048 99), (488, .union 4048 113),
  (1052, .union 4048 116), (87, .union 4048 172), (157, .union 4048 198), (116, .union 4048 203), (765, .union 4064 71),
  (283, .union 4064 169), (696, .union 4064 179), (324, .union 4064 230), (1108, .union 4080 170), (1187, .fixed 7 false),
  (1187, .fixed 11 false), (1187, .fixed 13 false), (1187, .fixed 14 false), (80733, .fixed 15 true), (1644, .fixed 19 false),
  (1644, .fixed 21 false), (1644, .fixed 22 false), (1644, .fixed 25 false), (1644, .fixed 26 false), (1644, .fixed 28 false),
  (1644, .fixed 35 false), (1644, .fixed 37 false), (1644, .fixed 38 false), (1644, .fixed 41 false), (1644, .fixed 42 false),
  (1644, .fixed 44 false), (2100, .fixed 49 false), (2100, .fixed 50 false), (2100, .fixed 52 false), (2100, .fixed 56 false),
  (1644, .fixed 67 false), (1644, .fixed 69 false), (1644, .fixed 70 false), (1644, .fixed 73 false), (1644, .fixed 74 false),
  (1644, .fixed 76 false), (2100, .fixed 81 false), (2100, .fixed 82 false), (2100, .fixed 84 false), (2100, .fixed 88 false),
  (2100, .fixed 97 false), (2100, .fixed 98 false), (2100, .fixed 100 false), (2100, .fixed 104 false), (2556, .fixed 112 false),
  (1674, .fixed 131 false), (1674, .fixed 133 false), (1674, .fixed 134 false), (1674, .fixed 137 false), (1674, .fixed 138 false),
  (1674, .fixed 140 false), (2131, .fixed 145 false), (2131, .fixed 146 false), (2131, .fixed 148 false), (2131, .fixed 152 false),
  (2131, .fixed 161 false), (2131, .fixed 162 false), (2131, .fixed 164 false), (2131, .fixed 168 false), (2587, .fixed 176 false),
  (2131, .fixed 193 false), (2131, .fixed 194 false), (2131, .fixed 196 false), (2131, .fixed 200 false), (2587, .fixed 208 false),
  (2587, .fixed 224 false), (9520, .known 3967), (9419, .known 4031), (9419, .known 4063), (9419, .known 4079),
  (7919, .known 4087), (7919, .known 4091), (7919, .known 4093), (7919, .known 4094), (12000, .known 4095)]

def cardinalityTwelveEightTiedFourNode3 : ShapeUnsat 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix3 :=
  .leaf cardinalityTwelveEightTiedFourRows3 (lpPass_from_twelveFast cardinalityTwelveEightTiedFourShape (shapeKnown 12 cardinalityTwelveEightTiedFourShape) cardinalityTwelveEightTiedFourFix3
    cardinalityTwelveEightTiedFourRows3 cardinalityTwelveEightTiedFourSlots cardinalityTwelveEightTiedFourSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveEightTiedFourNode3
end UnionClosedBoundary.FiniteMask
