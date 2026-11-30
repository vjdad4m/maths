import CardinalityTwelveSevenTiedFourPlusSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourPlusRows2 : ShapeLPCombo 12 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (10, .score 3), (10, .score 4),
  (10, .score 5), (10, .score 6), (19, .score 11), (62, .union 25 7), (6, .union 37 25),
  (104, .union 42 7), (32, .union 42 28), (92, .union 49 7), (32, .union 50 41), (26, .union 53 28),
  (181, .union 56 7), (36, .union 60 7), (87, .union 69 58), (62, .union 74 7), (32, .union 74 22),
  (32, .union 74 38), (32, .union 76 37), (37, .union 76 50), (76, .union 77 51), (32, .union 81 13),
  (5, .union 81 37), (32, .union 82 25), (32, .union 82 38), (98, .union 82 44), (26, .union 83 45),
  (32, .union 83 50), (130, .union 84 41), (28, .union 84 53), (62, .union 86 7), (130, .union 88 7),
  (3, .union 88 49), (52, .union 89 39), (87, .union 92 7), (62, .union 97 7), (100, .union 97 26),
  (47, .union 98 28), (27, .union 98 57), (62, .union 101 26), (14, .union 101 58), (1, .union 101 89),
  (48, .union 102 89), (32, .union 104 35), (41, .union 105 7), (52, .union 105 28), (76, .union 106 7),
  (3, .union 106 50), (23, .union 106 53), (101, .union 108 7), (46, .union 113 7), (55, .union 113 11),
  (101, .union 114 7), (71, .union 116 7), (3, .union 116 60), (27, .union 116 75), (25, .union 2051 7),
  (58, .union 2051 44), (1, .union 2053 13), (1, .union 2053 21), (1, .union 2053 69), (51, .union 2053 73),
  (30, .union 2053 81), (83, .union 2054 81), (54, .union 2057 7), (48, .union 2057 98), (1, .union 2058 11),
  (38, .union 2058 21), (64, .union 2058 100), (102, .union 2060 7), (102, .union 2065 7), (54, .union 2066 7),
  (48, .union 2066 100), (50, .union 2068 100), (52, .union 2068 104), (121, .union 2072 7), (24, .union 2073 7),
  (24, .union 2074 7), (24, .union 2076 7), (54, .union 2081 7), (48, .union 2081 70), (5, .union 2082 28),
  (1, .union 2082 38), (97, .union 2082 104), (102, .union 2084 7), (121, .union 2088 7), (24, .union 2089 7),
  (24, .union 2090 7), (24, .union 2092 7), (121, .union 2096 7), (24, .union 2097 7), (48, .union 2104 7),
  (54, .union 2113 7), (48, .union 2113 88), (102, .union 2114 7), (75, .union 2116 13), (27, .union 2116 35),
  (121, .union 2120 7), (24, .union 2121 7), (24, .union 2122 7), (24, .union 2124 7), (121, .union 2128 7),
  (24, .union 2129 7), (24, .union 2130 7), (24, .union 2132 7), (48, .union 2136 7), (121, .union 2144 7),
  (24, .union 2145 7), (24, .union 2146 7), (24, .union 2148 7), (48, .union 2152 7), (48, .union 2160 7),
  (46, .union 3968 35), (76, .union 3968 46), (15, .union 3968 86), (101, .union 3968 90), (28, .union 3968 102),
  (125, .union 3968 120), (76, .union 3969 29), (37, .union 3969 45), (93, .union 3969 76), (76, .union 3969 99),
  (92, .union 3970 7), (6, .union 3970 44), (30, .union 3970 55), (62, .union 3970 60), (12, .union 3970 67),
  (76, .union 3970 78), (5, .union 3970 84), (26, .union 3971 42), (96, .union 3971 52), (76, .union 3972 27),
  (76, .union 3972 30), (76, .union 3972 54), (46, .union 3972 69), (7, .union 3972 105), (122, .union 3973 112),
  (62, .union 3974 25), (60, .union 3974 112), (174, .union 3976 7), (21, .union 3976 19), (57, .union 3976 49),
  (53, .union 3976 70), (13, .union 3976 92), (56, .union 3977 22), (67, .union 3977 52), (40, .union 3977 98),
  (132, .union 3978 7), (10, .union 3978 69), (19, .union 3978 75), (59, .union 3980 21), (13, .union 3980 45),
  (14, .union 3980 67), (10, .union 3980 71), (36, .union 3980 74), (30, .union 3980 75), (306, .union 3984 7),
  (11, .union 3984 35), (78, .union 3985 38), (84, .union 3985 67), (101, .union 3986 37), (61, .union 3986 73),
  (46, .union 3988 21), (74, .union 3988 57), (43, .union 3988 71), (203, .union 3992 7), (241, .union 4000 7),
  (76, .union 4000 43), (65, .union 4001 7), (55, .union 4001 22), (42, .union 4001 70), (52, .union 4002 15),
  (42, .union 4002 47), (50, .union 4002 73), (18, .union 4002 83), (88, .union 4004 11), (16, .union 4004 13),
  (58, .union 4004 50), (203, .union 4008 7), (203, .union 4016 7), (306, .union 4032 7), (11, .union 4032 49),
  (19, .union 4033 13), (144, .union 4033 14), (52, .union 4034 23), (33, .union 4034 67), (76, .union 4034 85),
  (123, .union 4036 19), (27, .union 4036 35), (12, .union 4036 81), (203, .union 4040 7), (203, .union 4048 7),
  (203, .union 4064 7), (5666, .fixed 7 true), (860, .known 4031), (860, .known 4063), (860, .known 4079),
  (860, .known 4087), (798, .known 4091), (798, .known 4093), (798, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedFourPlusNode2 : ShapeUnsat 12 cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusFix2 :=
  .leaf cardinalityTwelveSevenTiedFourPlusRows2 (lpPass_from_twelveFast cardinalityTwelveSevenTiedFourPlusShape (shapeKnown 12 cardinalityTwelveSevenTiedFourPlusShape) cardinalityTwelveSevenTiedFourPlusFix2
    cardinalityTwelveSevenTiedFourPlusRows2 cardinalityTwelveSevenTiedFourPlusSlots cardinalityTwelveSevenTiedFourPlusSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedFourPlusNode2
end UnionClosedBoundary.FiniteMask
