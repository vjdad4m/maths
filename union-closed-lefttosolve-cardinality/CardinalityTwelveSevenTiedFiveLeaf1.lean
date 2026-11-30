import CardinalityTwelveSevenTiedFiveSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFiveRows1 : ShapeLPCombo 12 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (11, .score 6), (24, .score 7), (107, .union 71 57), (107, .union 99 30),
  (107, .union 101 89), (107, .union 102 90), (45, .union 113 78), (44, .union 114 108), (86, .union 120 39),
  (6, .union 3968 43), (41, .union 3968 77), (107, .union 3968 83), (107, .union 3968 92), (78, .union 3968 116),
  (101, .union 3969 43), (71, .union 3969 45), (36, .union 3970 45), (107, .union 3970 46), (107, .union 3970 85),
  (10, .union 3971 106), (29, .union 3971 114), (107, .union 3972 51), (35, .union 3972 114), (58, .union 3972 3971),
  (37, .union 3973 53), (30, .union 3974 23), (72, .union 3976 54), (63, .union 3976 113), (107, .union 3977 105),
  (49, .union 3978 75), (97, .union 3980 106), (21, .union 3980 3971), (107, .union 3984 15), (70, .union 3984 53),
  (35, .union 3985 54), (23, .union 3985 3973), (58, .union 3986 3978), (107, .union 3988 58), (11, .union 3988 3978),
  (107, .union 3992 27), (3, .union 3992 78), (8, .union 3992 3972), (77, .union 4000 23), (66, .union 4000 77),
  (107, .union 4000 86), (107, .union 4002 60), (107, .union 4004 29), (11, .union 4004 3974), (58, .union 4008 75),
  (2, .union 4016 3974), (58, .union 4016 3976), (21, .union 4032 39), (64, .union 4032 108), (29, .union 4032 116),
  (21, .union 4032 120), (58, .union 4032 3973), (58, .union 4032 4016), (58, .union 4033 3984), (60, .union 4033 4008),
  (58, .union 4034 3976), (60, .union 4034 3985), (11, .union 4036 3977), (15, .union 4036 3984), (60, .union 4036 3986),
  (21, .union 4036 4001), (11, .union 4036 4002), (21, .union 4040 3969), (97, .union 4040 4001), (43, .union 4048 3972),
  (75, .union 4048 3974), (60, .union 4064 78), (58, .union 4064 3969), (171, .fixed 7 false), (171, .fixed 11 false),
  (171, .fixed 13 false), (171, .fixed 14 false), (171, .fixed 19 false), (171, .fixed 21 false), (171, .fixed 22 false),
  (171, .fixed 25 false), (171, .fixed 26 false), (171, .fixed 28 false), (171, .fixed 35 false), (171, .fixed 37 false),
  (171, .fixed 38 false), (171, .fixed 41 false), (171, .fixed 42 false), (171, .fixed 44 false), (171, .fixed 49 false),
  (171, .fixed 50 false), (171, .fixed 52 false), (171, .fixed 56 false), (171, .fixed 67 false), (171, .fixed 69 false),
  (171, .fixed 70 false), (171, .fixed 73 false), (171, .fixed 74 false), (171, .fixed 76 false), (171, .fixed 81 false),
  (171, .fixed 82 false), (171, .fixed 84 false), (171, .fixed 88 false), (171, .fixed 97 false), (171, .fixed 98 false),
  (171, .fixed 100 false), (171, .fixed 104 false), (171, .fixed 112 false), (849, .known 4031), (849, .known 4063),
  (849, .known 4079), (849, .known 4087), (849, .known 4091), (849, .known 4093), (849, .known 4094),
  (1200, .known 4095)]

def cardinalityTwelveSevenTiedFiveNode1 : ShapeUnsat 12 cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveFix1 :=
  .leaf cardinalityTwelveSevenTiedFiveRows1 (lpPass_from_twelveFast cardinalityTwelveSevenTiedFiveShape (shapeKnown 12 cardinalityTwelveSevenTiedFiveShape) cardinalityTwelveSevenTiedFiveFix1
    cardinalityTwelveSevenTiedFiveRows1 cardinalityTwelveSevenTiedFiveSlots cardinalityTwelveSevenTiedFiveSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedFiveNode1
end UnionClosedBoundary.FiniteMask
