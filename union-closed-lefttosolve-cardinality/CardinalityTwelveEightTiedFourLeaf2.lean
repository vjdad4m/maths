import CardinalityTwelveEightTiedFourSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedFourRows2 : ShapeLPCombo 12 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (9, .score 6), (9, .score 7), (28, .score 8), (106, .union 171 87),
  (106, .union 174 59), (6, .union 179 91), (24, .union 179 93), (76, .union 179 94), (60, .union 181 121),
  (106, .union 182 109), (49, .union 186 115), (30, .union 188 94), (22, .union 206 173), (58, .union 206 186),
  (63, .union 211 103), (8, .union 214 121), (29, .union 217 107), (58, .union 218 115), (33, .union 230 205),
  (65, .union 234 229), (54, .union 236 214), (22, .union 236 227), (79, .union 242 117), (83, .union 244 93),
  (27, .union 3840 117), (6, .union 3840 167), (76, .union 3840 188), (106, .union 3840 199), (30, .union 3840 236),
  (85, .union 3841 173), (106, .union 3841 248), (39, .union 3842 121), (106, .union 3842 124), (46, .union 3842 213),
  (24, .union 3843 203), (44, .union 3843 211), (85, .union 3844 227), (106, .union 3844 241), (73, .union 3845 47),
  (47, .union 3846 181), (106, .union 3848 55), (31, .union 3848 214), (54, .union 3848 220), (44, .union 3849 103),
  (4, .union 3849 107), (26, .union 3849 3846), (40, .union 3850 31), (33, .union 3850 47), (27, .union 3852 206),
  (104, .union 3856 62), (13, .union 3856 214), (73, .union 3856 230), (73, .union 3857 107), (22, .union 3858 110),
  (100, .union 3860 118), (6, .union 3864 79), (70, .union 3864 122), (24, .union 3864 244), (85, .union 3872 110),
  (53, .union 3872 220), (27, .union 3872 242), (73, .union 3873 3852), (37, .union 3874 122), (41, .union 3874 229),
  (41, .union 3876 234), (32, .union 3876 3843), (100, .union 3880 79), (100, .union 3888 91), (61, .union 3904 205),
  (27, .union 3904 3857), (27, .union 3904 3858), (27, .union 3904 3873), (22, .union 3904 3874), (27, .union 3904 3876),
  (100, .union 3905 233), (2, .union 3906 62), (77, .union 3906 217), (21, .union 3906 3849), (49, .union 3908 218),
  (51, .union 3908 3858), (12, .union 3912 205), (61, .union 3912 213), (27, .union 3912 3872), (100, .union 3920 155),
  (67, .union 3936 185), (6, .union 3936 233), (26, .union 3936 3850), (106, .union 3968 143), (31, .union 3968 157),
  (27, .union 3968 3845), (27, .union 3968 3846), (95, .union 3969 151), (5, .union 3969 3849), (66, .union 3970 31),
  (34, .union 3970 157), (61, .union 3972 158), (39, .union 3972 185), (100, .union 3976 61), (6, .union 3984 61),
  (12, .union 3984 151), (82, .union 3984 203), (6, .union 4000 118), (6, .union 4000 155), (42, .union 4000 157),
  (46, .union 4000 158), (100, .union 4032 167), (212, .fixed 7 false), (212, .fixed 11 false), (212, .fixed 13 false),
  (212, .fixed 14 false), (177, .fixed 15 false), (212, .fixed 19 false), (212, .fixed 21 false), (212, .fixed 22 false),
  (177, .fixed 23 false), (212, .fixed 25 false), (212, .fixed 26 false), (177, .fixed 27 false), (212, .fixed 28 false),
  (177, .fixed 29 false), (177, .fixed 30 false), (212, .fixed 35 false), (212, .fixed 37 false), (212, .fixed 38 false),
  (177, .fixed 39 false), (212, .fixed 41 false), (212, .fixed 42 false), (177, .fixed 43 false), (212, .fixed 44 false),
  (177, .fixed 45 false), (177, .fixed 46 false), (212, .fixed 49 false), (212, .fixed 50 false), (177, .fixed 51 false),
  (212, .fixed 52 false), (177, .fixed 53 false), (177, .fixed 54 false), (212, .fixed 56 false), (177, .fixed 57 false),
  (177, .fixed 58 false), (177, .fixed 60 false), (212, .fixed 67 false), (212, .fixed 69 false), (212, .fixed 70 false),
  (177, .fixed 71 false), (212, .fixed 73 false), (212, .fixed 74 false), (177, .fixed 75 false), (212, .fixed 76 false),
  (177, .fixed 77 false), (177, .fixed 78 false), (212, .fixed 81 false), (212, .fixed 82 false), (177, .fixed 83 false),
  (212, .fixed 84 false), (177, .fixed 85 false), (177, .fixed 86 false), (212, .fixed 88 false), (177, .fixed 89 false),
  (177, .fixed 90 false), (177, .fixed 92 false), (212, .fixed 97 false), (212, .fixed 98 false), (177, .fixed 99 false),
  (212, .fixed 100 false), (177, .fixed 101 false), (177, .fixed 102 false), (212, .fixed 104 false), (177, .fixed 105 false),
  (177, .fixed 106 false), (177, .fixed 108 false), (212, .fixed 112 false), (177, .fixed 113 false), (177, .fixed 114 false),
  (177, .fixed 116 false), (177, .fixed 120 false), (212, .fixed 131 false), (212, .fixed 133 false), (212, .fixed 134 false),
  (177, .fixed 135 false), (212, .fixed 137 false), (212, .fixed 138 false), (177, .fixed 139 false), (212, .fixed 140 false),
  (177, .fixed 141 false), (177, .fixed 142 false), (212, .fixed 145 false), (212, .fixed 146 false), (177, .fixed 147 false),
  (212, .fixed 148 false), (177, .fixed 149 false), (177, .fixed 150 false), (212, .fixed 152 false), (177, .fixed 153 false),
  (177, .fixed 154 false), (177, .fixed 156 false), (212, .fixed 161 false), (212, .fixed 162 false), (177, .fixed 163 false),
  (212, .fixed 164 false), (177, .fixed 165 false), (177, .fixed 166 false), (212, .fixed 168 false), (177, .fixed 169 false),
  (177, .fixed 170 false), (177, .fixed 172 false), (212, .fixed 176 false), (177, .fixed 177 false), (177, .fixed 178 false),
  (177, .fixed 180 false), (177, .fixed 184 false), (212, .fixed 193 false), (212, .fixed 194 false), (177, .fixed 195 false),
  (212, .fixed 196 false), (177, .fixed 197 false), (177, .fixed 198 false), (212, .fixed 200 false), (177, .fixed 201 false),
  (177, .fixed 202 false), (177, .fixed 204 false), (212, .fixed 208 false), (177, .fixed 209 false), (177, .fixed 210 false),
  (177, .fixed 212 false), (177, .fixed 216 false), (212, .fixed 224 false), (177, .fixed 225 false), (177, .fixed 226 false),
  (177, .fixed 228 false), (177, .fixed 232 false), (177, .fixed 240 false), (894, .known 3967), (894, .known 4031),
  (894, .known 4063), (894, .known 4079), (894, .known 4087), (894, .known 4091), (894, .known 4093),
  (894, .known 4094), (1200, .known 4095)]

def cardinalityTwelveEightTiedFourNode2 : ShapeUnsat 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix2 :=
  .leaf cardinalityTwelveEightTiedFourRows2 (lpPass_from_twelveFast cardinalityTwelveEightTiedFourShape (shapeKnown 12 cardinalityTwelveEightTiedFourShape) cardinalityTwelveEightTiedFourFix2
    cardinalityTwelveEightTiedFourRows2 cardinalityTwelveEightTiedFourSlots cardinalityTwelveEightTiedFourSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveEightTiedFourNode2
end UnionClosedBoundary.FiniteMask
