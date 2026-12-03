import CardinalityTwelveSixTwoTiedTriplesSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTwoTiedTriplesRows1 : ShapeLPCombo 12 := [
  (77, .score 0), (72, .score 1), (87, .score 2), (104, .score 3), (103, .score 4),
  (95, .score 5), (233, .score 6), (228, .score 9), (471, .union 448 39), (562, .union 448 43),
  (585, .union 449 23), (607, .union 450 15), (782, .union 450 27), (858, .union 450 30), (448, .union 451 45),
  (431, .union 451 46), (936, .union 452 53), (734, .union 452 54), (948, .union 453 58), (677, .union 453 60),
  (815, .union 454 60), (867, .union 454 61), (718, .union 455 29), (1082, .union 456 47), (879, .union 456 51),
  (126, .union 460 47), (150, .union 460 55), (865, .union 464 55), (971, .union 468 31), (56, .union 472 451),
  (463, .union 472 469), (137, .union 476 470), (578, .union 481 57), (881, .union 482 46), (684, .union 482 58),
  (30, .union 482 469), (297, .union 483 470), (319, .union 485 472), (273, .union 485 473), (296, .union 488 465),
  (96, .union 489 466), (286, .union 490 15), (153, .union 490 31), (1155, .union 496 39), (316, .union 497 472),
  (333, .union 498 458), (125, .union 498 470), (35, .union 504 459), (923, .union 3584 62), (653, .union 3584 458),
  (474, .union 3584 461), (277, .union 3584 489), (75, .union 3584 497), (939, .union 3585 29), (58, .union 3585 45),
  (1008, .union 3585 57), (383, .union 3586 15), (392, .union 3586 39), (527, .union 3586 460), (340, .union 3586 474),
  (659, .union 3586 486), (537, .union 3587 53), (209, .union 3587 55), (1109, .union 3587 464), (265, .union 3588 53),
  (747, .union 3588 480), (523, .union 3588 481), (99, .union 3588 496), (284, .union 3589 30), (653, .union 3589 465),
  (255, .union 3589 500), (1136, .union 3590 457), (862, .union 3591 451), (103, .union 3591 481), (1623, .union 3592 449),
  (304, .union 3592 457), (81, .union 3592 460), (341, .union 3593 54), (510, .union 3593 458), (642, .union 3594 459),
  (185, .union 3594 465), (745, .union 3595 27), (560, .union 3596 23), (7, .union 3598 450), (146, .union 3598 3585),
  (1038, .union 3600 59), (390, .union 3600 3598), (817, .union 3601 466), (696, .union 3601 467), (357, .union 3602 15),
  (179, .union 3602 465), (491, .union 3602 3589), (542, .union 3602 3597), (749, .union 3603 448), (179, .union 3604 455),
  (1219, .union 3604 484), (561, .union 3605 30), (357, .union 3606 45), (15, .union 3606 3603), (541, .union 3608 462),
  (144, .union 3608 465), (527, .union 3608 3590), (341, .union 3609 448), (205, .union 3612 484), (443, .union 3616 452),
  (369, .union 3616 468), (335, .union 3616 481), (943, .union 3616 488), (709, .union 3617 54), (821, .union 3617 3596),
  (66, .union 3617 3598), (599, .union 3618 466), (646, .union 3618 3593), (408, .union 3618 3610), (863, .union 3619 45),
  (981, .union 3620 43), (244, .union 3620 448), (256, .union 3620 3606), (67, .union 3621 483), (593, .union 3621 3600),
  (727, .union 3622 3594), (1295, .union 3624 480), (440, .union 3625 460), (430, .union 3626 483), (77, .union 3626 3590),
  (304, .union 3628 15), (805, .union 3632 23), (271, .union 3632 27), (236, .union 3632 492), (459, .union 3633 46),
  (526, .union 3634 3588), (323, .union 3636 43), (103, .union 3640 3585), (1000, .union 4032 51), (2347, .fixed 7 false),
  (2229, .fixed 11 false), (2120, .fixed 13 false), (2156, .fixed 14 false), (2239, .fixed 19 false), (2130, .fixed 21 false),
  (2166, .fixed 22 false), (2012, .fixed 25 false), (2047, .fixed 26 false), (1938, .fixed 28 false), (2292, .fixed 35 false),
  (2183, .fixed 37 false), (2219, .fixed 38 false), (2065, .fixed 41 false), (2101, .fixed 42 false), (1992, .fixed 44 false),
  (2075, .fixed 49 false), (2111, .fixed 50 false), (2002, .fixed 52 false), (1883, .fixed 56 false), (8810, .known 4063),
  (8635, .known 4079), (8601, .known 4087), (8990, .known 4091), (9349, .known 4093), (9231, .known 4094),
  (12000, .known 4095)]

def cardinalityTwelveSixTwoTiedTriplesNode1 : ShapeUnsat 12 cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesFix1 :=
  .leaf cardinalityTwelveSixTwoTiedTriplesRows1 (lpPass_from_twelveFast cardinalityTwelveSixTwoTiedTriplesShape (shapeKnown 12 cardinalityTwelveSixTwoTiedTriplesShape) cardinalityTwelveSixTwoTiedTriplesFix1
    cardinalityTwelveSixTwoTiedTriplesRows1 cardinalityTwelveSixTwoTiedTriplesSlots cardinalityTwelveSixTwoTiedTriplesSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSixTwoTiedTriplesNode1
end UnionClosedBoundary.FiniteMask
