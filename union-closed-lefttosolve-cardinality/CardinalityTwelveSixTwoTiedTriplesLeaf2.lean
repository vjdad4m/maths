import CardinalityTwelveSixTwoTiedTriplesSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTwoTiedTriplesRows2 : ShapeLPCombo 12 := [
  (150, .score 0), (150, .score 1), (150, .score 2), (73, .score 3), (73, .score 4),
  (73, .score 5), (167, .score 6), (167, .score 9), (1662, .union 56 7), (310, .union 448 23),
  (887, .union 448 30), (457, .union 448 53), (445, .union 448 54), (419, .union 449 22), (557, .union 449 44),
  (1166, .union 449 50), (12, .union 449 56), (1136, .union 450 21), (624, .union 450 41), (392, .union 450 46),
  (455, .union 451 22), (421, .union 451 58), (1166, .union 452 25), (278, .union 452 26), (709, .union 452 49),
  (875, .union 453 58), (875, .union 454 57), (2320, .union 456 7), (525, .union 456 54), (1166, .union 457 26),
  (494, .union 457 44), (250, .union 458 61), (115, .union 464 59), (203, .union 465 62), (2568, .union 472 7),
  (362, .union 473 7), (638, .union 473 38), (1000, .union 474 7), (988, .union 476 35), (12, .union 476 52),
  (2187, .union 480 7), (658, .union 480 27), (541, .union 481 11), (1096, .union 481 28), (84, .union 481 58),
  (562, .union 482 14), (344, .union 482 27), (12, .union 482 56), (804, .union 482 60), (133, .union 484 7),
  (342, .union 484 25), (212, .union 484 42), (720, .union 484 50), (315, .union 484 58), (2022, .union 488 7),
  (545, .union 488 53), (885, .union 489 7), (115, .union 489 44), (22, .union 490 7), (978, .union 490 52),
  (1000, .union 492 7), (2568, .union 496 7), (1000, .union 497 42), (1000, .union 498 7), (362, .union 500 7),
  (638, .union 500 41), (2000, .union 504 7), (920, .union 3584 29), (308, .union 3584 43), (196, .union 3584 46),
  (61, .union 3584 457), (449, .union 3584 458), (449, .union 3584 465), (449, .union 3584 468), (12, .union 3585 56),
  (151, .union 3585 458), (717, .union 3585 460), (1273, .union 3585 468), (115, .union 3586 30), (244, .union 3586 44),
  (398, .union 3586 49), (947, .union 3586 52), (449, .union 3586 466), (766, .union 3587 56), (109, .union 3587 448),
  (246, .union 3588 25), (12, .union 3588 56), (819, .union 3588 57), (449, .union 3588 460), (627, .union 3588 465),
  (201, .union 3589 59), (675, .union 3589 458), (66, .union 3590 61), (810, .union 3590 464), (2320, .union 3592 7),
  (525, .union 3592 22), (684, .union 3593 19), (481, .union 3593 26), (556, .union 3593 460), (831, .union 3594 49),
  (891, .union 3594 60), (1549, .union 3596 464), (172, .union 3596 466), (2320, .union 3600 7), (525, .union 3600 14),
  (680, .union 3601 37), (161, .union 3601 44), (51, .union 3601 50), (717, .union 3601 51), (113, .union 3601 62),
  (147, .union 3602 41), (375, .union 3602 43), (1002, .union 3602 45), (197, .union 3602 458), (486, .union 3604 37),
  (218, .union 3604 38), (292, .union 3604 41), (725, .union 3604 42), (2568, .union 3608 7), (324, .union 3609 38),
  (310, .union 3609 39), (366, .union 3609 44), (937, .union 3610 7), (63, .union 3610 37), (425, .union 3612 7),
  (411, .union 3612 35), (164, .union 3612 38), (2320, .union 3616 7), (82, .union 3616 29), (443, .union 3616 465),
  (857, .union 3617 11), (864, .union 3617 466), (183, .union 3618 25), (12, .union 3618 26), (841, .union 3618 28),
  (449, .union 3618 448), (236, .union 3618 466), (761, .union 3620 13), (312, .union 3620 14), (235, .union 3620 41),
  (414, .union 3620 46), (2568, .union 3624 7), (362, .union 3625 7), (262, .union 3625 21), (170, .union 3625 37),
  (31, .union 3625 54), (174, .union 3625 448), (1000, .union 3626 7), (714, .union 3628 19), (286, .union 3628 51),
  (1929, .union 3632 7), (638, .union 3632 13), (310, .union 3633 15), (319, .union 3633 43), (371, .union 3633 464),
  (1000, .union 3634 7), (1000, .union 3636 7), (2000, .union 3640 7), (2662, .union 4032 7), (697, .union 4033 7),
  (54, .union 4033 38), (752, .union 4034 7), (752, .union 4036 7), (1906, .union 4040 7), (1906, .union 4048 7),
  (1906, .union 4064 7), (50555, .fixed 7 true), (9331, .known 4063), (9331, .known 4079), (9331, .known 4087),
  (7561, .known 4091), (7561, .known 4093), (7561, .known 4094), (12000, .known 4095)]

def cardinalityTwelveSixTwoTiedTriplesNode2 : ShapeUnsat 12 cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesFix2 :=
  .leaf cardinalityTwelveSixTwoTiedTriplesRows2 (lpPass_from_twelveFast cardinalityTwelveSixTwoTiedTriplesShape (shapeKnown 12 cardinalityTwelveSixTwoTiedTriplesShape) cardinalityTwelveSixTwoTiedTriplesFix2
    cardinalityTwelveSixTwoTiedTriplesRows2 cardinalityTwelveSixTwoTiedTriplesSlots cardinalityTwelveSixTwoTiedTriplesSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSixTwoTiedTriplesNode2
end UnionClosedBoundary.FiniteMask
