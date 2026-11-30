import CardinalityTwelveSevenTiedFourSeparateSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourSeparateRows2 : ShapeLPCombo 12 := [
  (146, .score 0), (146, .score 1), (146, .score 2), (71, .score 3), (75, .score 4),
  (77, .score 5), (176, .score 7), (163, .score 8), (418, .union 25 7), (445, .union 43 7),
  (481, .union 51 7), (2237, .union 56 7), (725, .union 131 25), (695, .union 133 25), (782, .union 137 35),
  (126, .union 137 62), (1245, .union 138 7), (146, .union 139 7), (755, .union 140 22), (345, .union 140 42),
  (146, .union 141 7), (30, .union 145 26), (374, .union 145 35), (818, .union 145 37), (177, .union 146 7),
  (263, .union 146 35), (601, .union 146 41), (180, .union 146 49), (116, .union 147 7), (1222, .union 148 7),
  (57, .union 149 7), (59, .union 149 28), (522, .union 152 7), (816, .union 152 38), (785, .union 153 7),
  (785, .union 154 7), (785, .union 156 7), (1205, .union 161 7), (394, .union 162 7), (437, .union 162 14),
  (91, .union 162 22), (282, .union 162 28), (478, .union 164 13), (726, .union 164 50), (94, .union 166 26),
  (1725, .union 168 7), (421, .union 169 7), (342, .union 169 19), (763, .union 170 7), (763, .union 172 19),
  (1702, .union 176 7), (734, .union 177 7), (42, .union 178 14), (516, .union 180 7), (1403, .union 184 7),
  (983, .union 193 26), (654, .union 193 28), (108, .union 193 52), (738, .union 194 49), (963, .union 194 52),
  (44, .union 194 63), (789, .union 195 60), (838, .union 196 42), (907, .union 196 49), (789, .union 198 57),
  (1907, .union 200 7), (177, .union 200 38), (91, .union 200 49), (91, .union 200 52), (91, .union 202 56),
  (67, .union 203 54), (528, .union 204 51), (67, .union 205 50), (67, .union 206 53), (613, .union 208 14),
  (370, .union 208 30), (132, .union 209 7), (329, .union 209 13), (390, .union 210 7), (1039, .union 210 45),
  (31, .union 211 60), (1428, .union 212 7), (31, .union 213 46), (31, .union 214 57), (1124, .union 216 7),
  (370, .union 216 39), (604, .union 216 63), (849, .union 217 7), (577, .union 218 7), (272, .union 218 37),
  (849, .union 220 7), (1015, .union 224 11), (652, .union 224 13), (1406, .union 226 7), (4, .union 227 7),
  (571, .union 228 7), (407, .union 228 27), (62, .union 228 29), (368, .union 228 30), (4, .union 229 26),
  (4, .union 230 27), (2075, .union 232 7), (537, .union 233 7), (285, .union 233 26), (822, .union 234 7),
  (2046, .union 240 7), (652, .union 242 7), (786, .union 244 7), (2593, .union 3840 7), (478, .union 3840 54),
  (462, .union 3840 201), (45, .union 3841 56), (603, .union 3841 60), (374, .union 3841 178), (930, .union 3841 204),
  (518, .union 3841 209), (134, .union 3841 242), (622, .union 3842 28), (537, .union 3842 43), (886, .union 3842 46),
  (559, .union 3842 224), (997, .union 3843 50), (94, .union 3843 165), (1154, .union 3844 58), (146, .union 3844 142),
  (518, .union 3844 208), (786, .union 3844 241), (292, .union 3845 52), (64, .union 3845 56), (285, .union 3845 197),
  (450, .union 3845 209), (232, .union 3846 54), (858, .union 3846 57), (256, .union 3847 60), (337, .union 3847 61),
  (996, .union 3847 201), (1212, .union 3848 21), (590, .union 3848 22), (583, .union 3848 27), (942, .union 3848 53),
  (94, .union 3848 163), (1553, .union 3849 7), (18, .union 3849 19), (232, .union 3850 54), (102, .union 3850 202),
  (1406, .union 3850 225), (110, .union 3851 58), (756, .union 3852 7), (414, .union 3852 58), (145, .union 3852 140),
  (742, .union 3852 208), (110, .union 3853 50), (110, .union 3854 7), (1800, .union 3856 7), (426, .union 3856 38),
  (337, .union 3856 59), (822, .union 3856 236), (535, .union 3857 26), (686, .union 3857 44), (1339, .union 3858 41),
  (172, .union 3858 52), (504, .union 3858 197), (61, .union 3859 46), (675, .union 3860 7), (757, .union 3860 42),
  (583, .union 3860 202), (61, .union 3861 46), (56, .union 3862 43), (5, .union 3862 178), (2981, .union 3864 7),
  (26, .union 3865 7), (16, .union 3865 50), (291, .union 3865 52), (700, .union 3865 134), (76, .union 3866 25),
  (329, .union 3866 37), (313, .union 3866 178), (1176, .union 3868 7), (2234, .union 3872 7), (444, .union 3872 11),
  (368, .union 3872 14), (313, .union 3872 19), (1253, .union 3873 44), (272, .union 3873 3850), (458, .union 3873 3866),
  (43, .union 3874 25), (337, .union 3874 137), (1604, .union 3874 248), (24, .union 3875 26), (283, .union 3876 7),
  (224, .union 3876 21), (682, .union 3876 202), (793, .union 3876 3857), (24, .union 3877 134), (24, .union 3878 30),
  (2949, .union 3880 7), (1140, .union 3881 7), (141, .union 3882 7), (999, .union 3882 29), (392, .union 3884 23),
  (45, .union 3884 28), (298, .union 3884 30), (404, .union 3884 152), (2644, .union 3888 7), (218, .union 3888 180),
  (45, .union 3888 3850), (587, .union 3889 7), (293, .union 3889 28), (210, .union 3889 62), (421, .union 3890 15),
  (67, .union 3890 27), (116, .union 3890 150), (486, .union 3890 3849), (1061, .union 3892 7), (29, .union 3892 133),
  (2205, .union 3896 7), (2124, .union 3968 7), (143, .union 3968 3865), (693, .union 3969 7), (693, .union 3970 7),
  (693, .union 3972 7), (1660, .union 3976 7), (1617, .union 3984 7), (1585, .union 4000 7), (2588, .union 4032 7),
  (723, .union 4033 7), (723, .union 4034 7), (723, .union 4036 7), (1838, .union 4040 7), (1789, .union 4048 7),
  (1752, .union 4064 7), (77764, .fixed 7 true), (11000, .known 4031), (9225, .known 4063), (9282, .known 4079),
  (9357, .known 4087), (7647, .known 4091), (7647, .known 4093), (7647, .known 4094), (12000, .known 4095)]

def cardinalityTwelveSevenTiedFourSeparateNode2 : ShapeUnsat 12 cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateFix2 :=
  .leaf cardinalityTwelveSevenTiedFourSeparateRows2 (lpPass_from_twelveFast cardinalityTwelveSevenTiedFourSeparateShape (shapeKnown 12 cardinalityTwelveSevenTiedFourSeparateShape) cardinalityTwelveSevenTiedFourSeparateFix2
    cardinalityTwelveSevenTiedFourSeparateRows2 cardinalityTwelveSevenTiedFourSeparateSlots cardinalityTwelveSevenTiedFourSeparateSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedFourSeparateNode2
end UnionClosedBoundary.FiniteMask
