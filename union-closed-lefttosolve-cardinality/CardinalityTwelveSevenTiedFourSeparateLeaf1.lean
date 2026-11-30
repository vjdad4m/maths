import CardinalityTwelveSevenTiedFourSeparateSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourSeparateRows1 : ShapeLPCombo 12 := [
  (76, .score 0), (89, .score 1), (56, .score 2), (69, .score 3), (92, .score 4),
  (79, .score 5), (285, .score 7), (254, .score 8), (475, .union 131 59), (76, .union 133 45),
  (1006, .union 133 57), (47, .union 134 23), (354, .union 134 46), (116, .union 134 62), (215, .union 135 46),
  (451, .union 137 47), (538, .union 137 61), (463, .union 138 31), (1000, .union 140 63), (118, .union 142 15),
  (78, .union 146 39), (567, .union 148 46), (153, .union 149 15), (219, .union 150 60), (298, .union 153 57),
  (73, .union 161 45), (828, .union 162 45), (233, .union 163 27), (46, .union 166 53), (584, .union 168 43),
  (65, .union 168 45), (320, .union 168 57), (181, .union 169 51), (301, .union 170 29), (33, .union 176 39),
  (393, .union 180 27), (31, .union 193 29), (781, .union 194 43), (171, .union 195 57), (370, .union 195 60),
  (345, .union 196 45), (510, .union 196 46), (52, .union 197 15), (421, .union 199 15), (13, .union 199 30),
  (1128, .union 201 54), (133, .union 205 27), (524, .union 205 53), (256, .union 206 53), (262, .union 206 54),
  (884, .union 208 45), (378, .union 208 60), (31, .union 211 57), (101, .union 213 53), (260, .union 214 60),
  (314, .union 216 58), (253, .union 217 53), (114, .union 218 30), (483, .union 220 29), (371, .union 224 39),
  (684, .union 226 29), (237, .union 226 39), (174, .union 227 57), (167, .union 229 43), (404, .union 230 15),
  (397, .union 233 23), (257, .union 234 60), (853, .union 240 15), (198, .union 244 29), (172, .union 244 60),
  (296, .union 3840 29), (687, .union 3840 54), (1063, .union 3840 164), (672, .union 3840 216), (1714, .union 3841 30),
  (655, .union 3841 58), (243, .union 3842 15), (640, .union 3842 23), (305, .union 3842 30), (1042, .union 3842 51),
  (429, .union 3843 46), (804, .union 3843 210), (317, .union 3843 212), (151, .union 3844 58), (862, .union 3844 224),
  (1223, .union 3844 228), (140, .union 3844 241), (223, .union 3844 248), (418, .union 3845 39), (326, .union 3845 139),
  (860, .union 3845 197), (382, .union 3845 232), (903, .union 3846 55), (918, .union 3846 209), (878, .union 3847 152),
  (866, .union 3848 27), (645, .union 3848 43), (617, .union 3848 53), (324, .union 3848 58), (1059, .union 3849 59),
  (754, .union 3849 61), (1648, .union 3850 62), (405, .union 3851 148), (274, .union 3851 196), (1160, .union 3852 39),
  (508, .union 3852 51), (343, .union 3852 60), (523, .union 3853 61), (659, .union 3853 146), (773, .union 3854 176),
  (219, .union 3854 224), (1385, .union 3856 47), (299, .union 3856 213), (376, .union 3856 229), (134, .union 3856 236),
  (486, .union 3857 156), (235, .union 3857 169), (91, .union 3857 178), (208, .union 3858 45), (280, .union 3858 55),
  (135, .union 3858 140), (722, .union 3858 232), (288, .union 3859 203), (40, .union 3859 240), (471, .union 3860 53),
  (628, .union 3860 141), (84, .union 3860 150), (492, .union 3860 236), (437, .union 3861 138), (394, .union 3861 200),
  (369, .union 3862 29), (88, .union 3862 61), (184, .union 3862 154), (189, .union 3864 145), (405, .union 3864 195),
  (1014, .union 3864 202), (236, .union 3865 51), (396, .union 3865 142), (336, .union 3866 60), (105, .union 3866 3860),
  (101, .union 3868 30), (843, .union 3868 161), (1096, .union 3872 23), (434, .union 3872 27), (603, .union 3872 172),
  (205, .union 3872 177), (1332, .union 3873 31), (273, .union 3873 184), (74, .union 3873 3852), (116, .union 3874 147),
  (535, .union 3874 165), (863, .union 3874 204), (149, .union 3875 57), (375, .union 3875 166), (290, .union 3876 46),
  (265, .union 3876 149), (360, .union 3876 196), (1035, .union 3876 225), (601, .union 3877 194), (425, .union 3877 200),
  (402, .union 3878 193), (336, .union 3878 197), (98, .union 3878 208), (145, .union 3880 15), (498, .union 3880 55),
  (1134, .union 3880 198), (129, .union 3881 196), (698, .union 3881 3857), (637, .union 3882 145), (102, .union 3884 47),
  (1038, .union 3884 193), (231, .union 3888 135), (454, .union 3888 204), (789, .union 3888 212), (476, .union 3889 134),
  (286, .union 3890 200), (372, .union 3892 131), (418, .union 3892 200), (590, .union 3896 58), (77, .union 3968 54),
  (2452, .fixed 7 false), (2359, .fixed 11 false), (2594, .fixed 13 false), (2505, .fixed 14 false), (2195, .fixed 19 false),
  (2430, .fixed 21 false), (2341, .fixed 22 false), (2337, .fixed 25 false), (2248, .fixed 26 false), (2483, .fixed 28 false),
  (2286, .fixed 35 false), (2521, .fixed 37 false), (2432, .fixed 38 false), (2428, .fixed 41 false), (2339, .fixed 42 false),
  (2574, .fixed 44 false), (2264, .fixed 49 false), (2176, .fixed 50 false), (2411, .fixed 52 false), (2317, .fixed 56 false),
  (11000, .known 4031), (9178, .known 4063), (8878, .known 4079), (9415, .known 4087), (9722, .known 4091),
  (8950, .known 4093), (9242, .known 4094), (12000, .known 4095)]

def cardinalityTwelveSevenTiedFourSeparateNode1 : ShapeUnsat 12 cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateFix1 :=
  .leaf cardinalityTwelveSevenTiedFourSeparateRows1 (lpPass_from_twelveFast cardinalityTwelveSevenTiedFourSeparateShape (shapeKnown 12 cardinalityTwelveSevenTiedFourSeparateShape) cardinalityTwelveSevenTiedFourSeparateFix1
    cardinalityTwelveSevenTiedFourSeparateRows1 cardinalityTwelveSevenTiedFourSeparateSlots cardinalityTwelveSevenTiedFourSeparateSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedFourSeparateNode1
end UnionClosedBoundary.FiniteMask
