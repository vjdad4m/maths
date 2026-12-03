import CardinalityTwelveSixTiedPairFourSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTiedPairFourRows1 : ShapeLPCombo 12 := [
  (9, .score 0), (10, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (19, .score 6), (25, .score 8), (24, .union 43 23), (9, .union 193 30),
  (87, .union 193 31), (14, .union 193 59), (25, .union 194 29), (56, .union 194 60), (28, .union 195 61),
  (109, .union 196 58), (10, .union 197 60), (4, .union 199 23), (67, .union 199 51), (24, .union 200 29),
  (147, .union 201 54), (72, .union 203 23), (42, .union 204 195), (87, .union 205 43), (30, .union 206 45),
  (26, .union 208 27), (105, .union 208 39), (42, .union 208 51), (3, .union 208 206), (38, .union 210 23),
  (51, .union 210 45), (39, .union 214 206), (16, .union 217 27), (52, .union 217 58), (72, .union 218 57),
  (26, .union 220 46), (36, .union 220 53), (1, .union 224 15), (1, .union 225 23), (153, .union 225 30),
  (20, .union 226 216), (24, .union 227 59), (42, .union 227 196), (14, .union 228 55), (3, .union 229 47),
  (24, .union 229 208), (15, .union 230 201), (57, .union 233 230), (42, .union 234 193), (20, .union 236 61),
  (24, .union 236 193), (12, .union 236 202), (30, .union 236 234), (87, .union 241 60), (30, .union 242 233),
  (19, .union 244 217), (6, .union 244 227), (42, .union 244 242), (24, .union 248 193), (22, .union 248 202),
  (24, .union 248 220), (93, .union 3840 45), (84, .union 3840 47), (52, .union 3840 51), (48, .union 3840 59),
  (23, .union 3841 15), (135, .union 3841 46), (33, .union 3841 195), (37, .union 3841 209), (54, .union 3842 61),
  (151, .union 3842 197), (8, .union 3842 225), (51, .union 3843 29), (57, .union 3843 39), (17, .union 3843 224),
  (149, .union 3844 198), (30, .union 3844 204), (48, .union 3844 228), (42, .union 3845 200), (100, .union 3845 228),
  (73, .union 3846 55), (34, .union 3846 194), (17, .union 3846 202), (41, .union 3848 196), (97, .union 3848 202),
  (89, .union 3848 204), (55, .union 3849 194), (87, .union 3849 212), (124, .union 3850 15), (14, .union 3852 15),
  (20, .union 3852 232), (109, .union 3852 240), (20, .union 3853 224), (138, .union 3856 53), (20, .union 3856 210),
  (69, .union 3856 212), (142, .union 3857 216), (124, .union 3858 209), (15, .union 3860 54), (40, .union 3860 210),
  (87, .union 3860 213), (20, .union 3861 60), (142, .union 3864 224), (20, .union 3865 224), (20, .union 3868 62),
  (50, .union 3872 43), (47, .union 3872 195), (130, .union 3872 226), (74, .union 3873 29), (68, .union 3873 200),
  (65, .union 3874 200), (59, .union 3874 229), (142, .union 3876 232), (20, .union 3877 62), (82, .union 3880 57),
  (8, .union 3880 196), (53, .union 3880 240), (20, .union 3881 62), (20, .union 3884 244), (22, .union 3888 23),
  (120, .union 3888 27), (26, .union 3889 62), (20, .union 3892 57), (20, .union 3896 194), (72, .union 4032 211),
  (5, .union 4032 212), (33, .union 4032 214), (15, .union 4032 248), (200, .fixed 7 false), (200, .fixed 11 false),
  (210, .fixed 13 false), (200, .fixed 14 false), (200, .fixed 19 false), (210, .fixed 21 false), (200, .fixed 22 false),
  (210, .fixed 25 false), (200, .fixed 26 false), (210, .fixed 28 false), (200, .fixed 35 false), (210, .fixed 37 false),
  (200, .fixed 38 false), (210, .fixed 41 false), (200, .fixed 42 false), (210, .fixed 44 false), (210, .fixed 49 false),
  (200, .fixed 50 false), (210, .fixed 52 false), (210, .fixed 56 false), (892, .known 4063), (892, .known 4079),
  (892, .known 4087), (892, .known 4091), (861, .known 4093), (892, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSixTiedPairFourNode1 : ShapeUnsat 12 cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourFix1 :=
  .leaf cardinalityTwelveSixTiedPairFourRows1 (lpPass_from_twelveFast cardinalityTwelveSixTiedPairFourShape (shapeKnown 12 cardinalityTwelveSixTiedPairFourShape) cardinalityTwelveSixTiedPairFourFix1
    cardinalityTwelveSixTiedPairFourRows1 cardinalityTwelveSixTiedPairFourSlots cardinalityTwelveSixTiedPairFourSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSixTiedPairFourNode1
end UnionClosedBoundary.FiniteMask
