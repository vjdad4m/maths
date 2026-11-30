import CardinalityTwelveSevenTiedFiveSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFiveRows2 : ShapeLPCombo 12 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (11, .score 6), (18, .score 7), (70, .union 25 7), (39, .union 37 25),
  (98, .union 41 7), (39, .union 44 26), (39, .union 49 11), (55, .union 52 7), (169, .union 56 7),
  (49, .union 58 7), (39, .union 67 49), (39, .union 69 25), (39, .union 69 41), (39, .union 69 53),
  (39, .union 70 26), (39, .union 70 42), (39, .union 70 50), (22, .union 73 49), (22, .union 74 50),
  (55, .union 75 7), (100, .union 76 52), (17, .union 76 58), (57, .union 77 50), (55, .union 81 7),
  (14, .union 81 43), (89, .union 81 44), (21, .union 82 75), (21, .union 84 41), (120, .union 84 42),
  (18, .union 84 45), (169, .union 88 7), (18, .union 89 74), (49, .union 92 7), (10, .union 92 35),
  (28, .union 97 74), (11, .union 99 11), (33, .union 99 26), (48, .union 100 26), (55, .union 101 7),
  (21, .union 101 28), (26, .union 102 29), (169, .union 104 7), (8, .union 105 29), (61, .union 105 82),
  (22, .union 105 86), (90, .union 106 19), (49, .union 108 7), (15, .union 108 31), (14, .union 108 82),
  (169, .union 112 7), (49, .union 113 7), (41, .union 113 76), (43, .union 114 47), (40, .union 116 15),
  (31, .union 116 44), (104, .union 120 7), (109, .union 124 7), (52, .union 3968 7), (18, .union 3968 22),
  (76, .union 3968 51), (38, .union 3968 53), (90, .union 3968 57), (76, .union 3968 83), (47, .union 3968 114),
  (26, .union 3969 19), (26, .union 3969 21), (76, .union 3969 27), (90, .union 3969 60), (20, .union 3969 77),
  (28, .union 3969 86), (32, .union 3969 92), (76, .union 3970 30), (25, .union 3970 58), (28, .union 3970 78),
  (76, .union 3970 85), (73, .union 3970 89), (19, .union 3970 116), (11, .union 3971 25), (137, .union 3971 28),
  (26, .union 3972 14), (43, .union 3972 29), (62, .union 3972 43), (76, .union 3972 54), (90, .union 3972 90),
  (135, .union 3973 98), (13, .union 3973 108), (97, .union 3974 97), (51, .union 3974 102), (273, .union 3976 7),
  (45, .union 3976 39), (130, .union 3977 22), (41, .union 3977 50), (26, .union 3978 11), (47, .union 3978 21),
  (3, .union 3978 52), (63, .union 3978 82), (33, .union 3978 99), (51, .union 3980 49), (83, .union 3980 67),
  (6, .union 3980 69), (32, .union 3980 70), (273, .union 3984 7), (18, .union 3984 39), (27, .union 3984 86),
  (148, .union 3985 38), (23, .union 3985 98), (83, .union 3986 37), (88, .union 3986 100), (30, .union 3988 11),
  (45, .union 3988 45), (63, .union 3988 71), (33, .union 3988 97), (194, .union 3992 7), (241, .union 4000 7),
  (76, .union 4000 46), (32, .union 4001 7), (23, .union 4001 15), (26, .union 4001 37), (91, .union 4001 74),
  (70, .union 4002 13), (75, .union 4002 21), (26, .union 4002 35), (21, .union 4004 19), (14, .union 4004 45),
  (136, .union 4004 73), (194, .union 4008 7), (194, .union 4016 7), (258, .union 4032 7), (11, .union 4032 19),
  (48, .union 4032 78), (119, .union 4033 14), (26, .union 4033 67), (26, .union 4033 69), (77, .union 4034 13),
  (63, .union 4034 23), (8, .union 4034 49), (22, .union 4034 100), (14, .union 4036 7), (42, .union 4036 11),
  (3, .union 4036 14), (112, .union 4036 35), (194, .union 4040 7), (194, .union 4048 7), (194, .union 4064 7),
  (3642, .fixed 7 true), (847, .known 4031), (847, .known 4063), (847, .known 4079), (847, .known 4087),
  (812, .known 4091), (812, .known 4093), (812, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedFiveNode2 : ShapeUnsat 12 cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveFix2 :=
  .leaf cardinalityTwelveSevenTiedFiveRows2 (lpPass_from_twelveFast cardinalityTwelveSevenTiedFiveShape (shapeKnown 12 cardinalityTwelveSevenTiedFiveShape) cardinalityTwelveSevenTiedFiveFix2
    cardinalityTwelveSevenTiedFiveRows2 cardinalityTwelveSevenTiedFiveSlots cardinalityTwelveSevenTiedFiveSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedFiveNode2
end UnionClosedBoundary.FiniteMask
