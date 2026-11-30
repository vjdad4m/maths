import CardinalityTwelveEightTiedFourSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedFourRows5 : ShapeLPCombo 12 := [
  (20, .score 0), (20, .score 1), (20, .score 2), (5, .score 3), (5, .score 4),
  (5, .score 5), (5, .score 6), (5, .score 7), (16, .score 8), (78, .union 14 7),
  (78, .union 19 7), (53, .union 27 7), (55, .union 29 7), (55, .union 30 7), (85, .union 37 7),
  (53, .union 43 7), (55, .union 45 7), (55, .union 46 7), (53, .union 51 7), (55, .union 53 7),
  (55, .union 54 7), (2, .union 56 19), (129, .union 58 7), (138, .union 60 7), (78, .union 67 7),
  (8, .union 67 56), (75, .union 69 56), (25, .union 70 56), (55, .union 77 7), (55, .union 78 7),
  (53, .union 83 7), (55, .union 85 7), (55, .union 86 7), (266, .union 88 7), (2, .union 90 19),
  (53, .union 99 7), (55, .union 101 7), (55, .union 102 7), (266, .union 104 7), (2, .union 106 11),
  (266, .union 112 7), (28, .union 112 11), (42, .union 113 90), (50, .union 114 108), (2, .union 114 113),
  (310, .union 120 7), (80, .union 121 7), (78, .union 131 7), (8, .union 131 120), (71, .union 133 56),
  (53, .union 139 7), (55, .union 141 7), (55, .union 142 7), (53, .union 147 7), (55, .union 149 7),
  (55, .union 150 7), (4, .union 152 37), (75, .union 153 92), (21, .union 153 106), (79, .union 154 7),
  (75, .union 154 92), (2, .union 154 153), (187, .union 156 7), (53, .union 163 7), (55, .union 165 7),
  (55, .union 166 7), (266, .union 168 7), (2, .union 170 11), (49, .union 170 60), (266, .union 176 7),
  (54, .union 177 11), (2, .union 177 131), (293, .union 184 7), (25, .union 184 22), (98, .union 185 7),
  (23, .union 186 57), (53, .union 195 7), (55, .union 197 7), (55, .union 198 7), (266, .union 200 7),
  (2, .union 200 11), (75, .union 202 108), (34, .union 202 124), (6, .union 202 188), (266, .union 208 7),
  (40, .union 209 116), (4, .union 209 186), (2, .union 210 19), (77, .union 210 89), (318, .union 216 7),
  (71, .union 217 122), (61, .union 217 124), (73, .union 220 7), (89, .union 220 122), (266, .union 224 7),
  (2, .union 224 67), (10, .union 225 210), (35, .union 225 212), (48, .union 226 57), (108, .union 228 89),
  (75, .union 228 178), (314, .union 232 7), (4, .union 232 69), (77, .union 234 7), (6, .union 234 121),
  (77, .union 234 225), (71, .union 236 233), (292, .union 240 7), (68, .union 241 226), (40, .union 242 108),
  (99, .union 244 7), (322, .union 248 7), (114, .union 249 7), (99, .union 250 7), (15, .union 250 57),
  (360, .union 3840 7), (111, .union 3841 178), (100, .union 3841 204), (134, .union 3842 114), (33, .union 3842 116),
  (23, .union 3842 177), (22, .union 3842 185), (114, .union 3844 56), (99, .union 3844 57), (26, .union 3847 200),
  (13, .union 3847 209), (373, .union 3848 7), (7, .union 3849 39), (134, .union 3849 170), (34, .union 3849 177),
  (92, .union 3850 116), (83, .union 3850 172), (83, .union 3852 7), (73, .union 3852 177), (21, .union 3852 218),
  (373, .union 3856 7), (89, .union 3857 13), (22, .union 3857 169), (64, .union 3857 180), (83, .union 3858 7),
  (28, .union 3858 176), (64, .union 3858 225), (10, .union 3860 69), (86, .union 3860 90), (56, .union 3860 186),
  (26, .union 3860 224), (366, .union 3864 7), (118, .union 3865 7), (7, .union 3866 7), (25, .union 3866 185),
  (87, .union 3866 204), (121, .union 3868 7), (373, .union 3872 7), (156, .union 3873 188), (15, .union 3873 226),
  (4, .union 3873 228), (83, .union 3874 7), (92, .union 3874 236), (44, .union 3876 58), (5, .union 3876 180),
  (128, .union 3876 209), (366, .union 3880 7), (118, .union 3881 7), (28, .union 3882 168), (16, .union 3882 185),
  (75, .union 3882 233), (121, .union 3884 7), (366, .union 3888 7), (7, .union 3889 7), (22, .union 3889 116),
  (26, .union 3889 240), (63, .union 3889 244), (118, .union 3890 7), (121, .union 3892 7), (339, .union 3896 7),
  (41, .union 3897 7), (41, .union 3898 7), (158, .union 3900 7), (373, .union 3904 7), (83, .union 3905 7),
  (92, .union 3905 180), (52, .union 3906 169), (100, .union 3906 212), (22, .union 3906 217), (28, .union 3908 88),
  (64, .union 3908 201), (86, .union 3908 242), (366, .union 3912 7), (7, .union 3913 7), (112, .union 3913 218),
  (118, .union 3914 7), (121, .union 3916 7), (366, .union 3920 7), (7, .union 3921 7), (112, .union 3921 113),
  (118, .union 3922 7), (121, .union 3924 7), (339, .union 3928 7), (41, .union 3929 7), (41, .union 3930 7),
  (72, .union 3932 7), (282, .union 3936 7), (74, .union 3936 105), (10, .union 3936 108), (118, .union 3937 7),
  (91, .union 3938 7), (28, .union 3938 104), (121, .union 3940 7), (339, .union 3944 7), (116, .union 3945 7),
  (69, .union 3946 7), (54, .union 3948 7), (339, .union 3952 7), (153, .union 3953 7), (175, .union 3954 7),
  (44, .union 3956 7), (12, .union 3960 22), (56, .union 3960 90), (38, .union 3960 92), (56, .union 3960 105),
  (15, .union 3960 124), (117, .union 3960 252), (373, .union 3968 7), (13, .union 3969 58), (56, .union 3969 105),
  (12, .union 3969 106), (13, .union 3969 108), (32, .union 3969 153), (22, .union 3969 186), (28, .union 3969 208),
  (53, .union 3970 106), (122, .union 3970 201), (83, .union 3972 7), (94, .union 3972 152), (366, .union 3976 7),
  (7, .union 3977 7), (112, .union 3977 152), (118, .union 3978 7), (121, .union 3980 7), (366, .union 3984 7),
  (118, .union 3985 7), (118, .union 3986 7), (9, .union 3988 7), (84, .union 3988 152), (27, .union 3988 218),
  (339, .union 3992 7), (185, .union 3993 7), (41, .union 3994 7), (223, .union 3996 7), (366, .union 4000 7),
  (118, .union 4001 7), (118, .union 4002 7), (9, .union 4004 7), (112, .union 4004 169), (339, .union 4008 7),
  (41, .union 4009 7), (69, .union 4010 7), (44, .union 4012 7), (339, .union 4016 7), (41, .union 4017 7),
  (69, .union 4018 7), (49, .union 4020 7), (11, .union 4024 14), (89, .union 4024 38), (50, .union 4024 121),
  (52, .union 4024 172), (56, .union 4024 186), (34, .union 4024 242), (366, .union 4032 7), (21, .union 4033 7),
  (97, .union 4033 106), (103, .union 4034 7), (15, .union 4034 233), (121, .union 4036 7), (339, .union 4040 7),
  (41, .union 4041 7), (41, .union 4042 7), (44, .union 4044 7), (339, .union 4048 7), (69, .union 4049 7),
  (41, .union 4050 7), (44, .union 4052 7), (52, .union 4056 22), (53, .union 4056 75), (23, .union 4056 121),
  (56, .union 4056 153), (30, .union 4056 154), (26, .union 4056 210), (52, .union 4056 212), (339, .union 4064 7),
  (41, .union 4065 7), (41, .union 4066 7), (44, .union 4068 7), (64, .union 4072 70), (18, .union 4072 133),
  (89, .union 4072 134), (52, .union 4072 172), (3, .union 4072 202), (66, .union 4072 210), (4, .union 4080 19),
  (89, .union 4080 21), (88, .union 4080 35), (27, .union 4080 180), (56, .union 4080 226), (29, .union 4080 241),
  (30, .union 4088 113), (52, .union 4088 124), (68, .union 4088 202), (5, .union 4088 210), (6, .union 4088 217),
  (63, .union 4088 241), (21457, .fixed 7 true), (191, .fixed 25 false), (191, .fixed 26 false), (192, .fixed 28 false),
  (191, .fixed 41 false), (191, .fixed 42 false), (192, .fixed 44 false), (191, .fixed 49 false), (191, .fixed 50 false),
  (192, .fixed 52 false), (191, .fixed 73 false), (191, .fixed 74 false), (192, .fixed 76 false), (191, .fixed 81 false),
  (191, .fixed 82 false), (192, .fixed 84 false), (191, .fixed 97 false), (191, .fixed 98 false), (192, .fixed 100 false),
  (191, .fixed 137 false), (191, .fixed 138 false), (192, .fixed 140 false), (191, .fixed 145 false), (191, .fixed 146 false),
  (192, .fixed 148 false), (191, .fixed 161 false), (191, .fixed 162 false), (192, .fixed 164 false), (191, .fixed 193 false),
  (191, .fixed 194 false), (192, .fixed 196 false), (984, .known 3967), (984, .known 4031), (984, .known 4063),
  (984, .known 4079), (984, .known 4087), (649, .known 4091), (645, .known 4093), (645, .known 4094),
  (1200, .known 4095)]

def cardinalityTwelveEightTiedFourNode5 : ShapeUnsat 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix5 :=
  .leaf cardinalityTwelveEightTiedFourRows5 (lpPass_from_twelveFast cardinalityTwelveEightTiedFourShape (shapeKnown 12 cardinalityTwelveEightTiedFourShape) cardinalityTwelveEightTiedFourFix5
    cardinalityTwelveEightTiedFourRows5 cardinalityTwelveEightTiedFourSlots cardinalityTwelveEightTiedFourSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveEightTiedFourNode5
end UnionClosedBoundary.FiniteMask
