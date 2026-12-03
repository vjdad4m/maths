import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows15 : ShapeLPCombo 12 := [
  (30, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (4, .score 4),
  (4, .score 5), (4, .score 6), (33, .score 7), (10, .score 9), (111, .union 385 15),
  (111, .union 385 23), (111, .union 385 27), (111, .union 385 29), (334, .union 385 30), (47, .union 385 31),
  (111, .union 385 39), (111, .union 385 43), (111, .union 385 45), (342, .union 385 46), (54, .union 385 47),
  (111, .union 385 51), (111, .union 385 53), (342, .union 385 54), (76, .union 385 55), (111, .union 385 57),
  (342, .union 385 58), (76, .union 385 59), (342, .union 385 60), (39, .union 385 61), (358, .union 385 62),
  (23, .union 385 63), (111, .union 385 71), (111, .union 385 75), (111, .union 385 77), (342, .union 385 78),
  (76, .union 385 79), (111, .union 385 83), (111, .union 385 85), (342, .union 385 86), (76, .union 385 87),
  (111, .union 385 89), (342, .union 385 90), (76, .union 385 91), (342, .union 385 92), (76, .union 385 93),
  (358, .union 385 94), (23, .union 385 95), (211, .union 385 99), (111, .union 385 101), (314, .union 385 102),
  (67, .union 385 103), (111, .union 385 105), (342, .union 385 106), (76, .union 385 107), (342, .union 385 108),
  (76, .union 385 109), (358, .union 385 110), (23, .union 385 111), (111, .union 385 113), (305, .union 385 114),
  (76, .union 385 115), (342, .union 385 116), (76, .union 385 117), (358, .union 385 118), (23, .union 385 119),
  (342, .union 385 120), (76, .union 385 121), (358, .union 385 122), (23, .union 385 123), (358, .union 385 124),
  (23, .union 385 125), (357, .union 385 126), (28, .union 394 102), (4, .union 396 114), (87, .union 398 385),
  (87, .union 406 385), (87, .union 410 385), (87, .union 412 385), (36, .union 414 385), (87, .union 422 385),
  (7, .union 424 30), (87, .union 426 385), (87, .union 428 385), (22, .union 430 385), (87, .union 434 385),
  (87, .union 436 385), (87, .union 440 385), (36, .union 444 385), (61, .union 452 432), (29, .union 452 442),
  (87, .union 454 385), (7, .union 456 442), (87, .union 458 385), (87, .union 460 385), (32, .union 462 404),
  (87, .union 466 385), (87, .union 468 385), (32, .union 470 418), (87, .union 472 385), (87, .union 482 385),
  (87, .union 484 385), (36, .union 486 385), (87, .union 488 385), (4, .union 492 462), (32, .union 492 464),
  (87, .union 496 385), (36, .union 498 385), (17, .union 3584 114), (220, .union 3584 385), (29, .union 3584 408),
  (29, .union 3584 418), (29, .union 3584 432), (6, .union 3584 456), (83, .union 3585 385), (370, .union 3586 385),
  (341, .union 3588 385), (29, .union 3588 452), (29, .union 3589 385), (58, .union 3589 394), (393, .union 3590 385),
  (64, .union 3591 385), (370, .union 3592 385), (110, .union 3593 402), (393, .union 3594 385), (64, .union 3595 385),
  (393, .union 3596 385), (64, .union 3597 385), (398, .union 3598 385), (370, .union 3600 385), (17, .union 3601 385),
  (9, .union 3601 402), (83, .union 3601 456), (393, .union 3602 385), (64, .union 3603 385), (393, .union 3604 385),
  (64, .union 3605 385), (398, .union 3606 385), (393, .union 3608 385), (64, .union 3609 385), (398, .union 3610 385),
  (398, .union 3612 385), (385, .union 3614 385), (370, .union 3616 385), (66, .union 3617 390), (44, .union 3617 424),
  (393, .union 3618 385), (64, .union 3619 385), (393, .union 3620 385), (64, .union 3621 385), (398, .union 3622 385),
  (393, .union 3624 385), (64, .union 3625 385), (398, .union 3626 385), (398, .union 3628 385), (385, .union 3630 385),
  (393, .union 3632 385), (64, .union 3633 385), (398, .union 3634 385), (398, .union 3636 385), (385, .union 3638 385),
  (398, .union 3640 385), (385, .union 3642 385), (385, .union 3644 385), (31, .union 3646 388), (23, .union 3646 390),
  (91, .union 3646 408), (117, .union 3646 420), (14, .union 3646 430), (370, .union 3648 385), (79, .union 3649 3646),
  (393, .union 3650 385), (64, .union 3651 385), (393, .union 3652 385), (64, .union 3653 385), (398, .union 3654 385),
  (393, .union 3656 385), (64, .union 3657 385), (398, .union 3658 385), (398, .union 3660 385), (385, .union 3662 385),
  (393, .union 3664 385), (64, .union 3665 385), (398, .union 3666 385), (398, .union 3668 385), (385, .union 3670 385),
  (398, .union 3672 385), (385, .union 3674 385), (385, .union 3676 385), (29, .union 3678 31), (36, .union 3678 61),
  (8, .union 3678 103), (135, .union 3678 392), (66, .union 3678 396), (75, .union 3678 450), (6, .union 3678 3649),
  (393, .union 3680 385), (64, .union 3681 385), (398, .union 3682 385), (398, .union 3684 385), (385, .union 3686 385),
  (398, .union 3688 385), (385, .union 3690 385), (385, .union 3692 385), (22, .union 3694 47), (135, .union 3694 386),
  (104, .union 3694 388), (37, .union 3694 448), (31, .union 3694 3587), (25, .union 3694 3649), (398, .union 3696 385),
  (402, .union 3698 385), (385, .union 3700 385), (135, .union 3702 400), (120, .union 3702 480), (55, .union 3702 3585),
  (23, .union 3702 3589), (385, .union 3704 385), (135, .union 3706 416), (69, .union 3706 448), (36, .union 3706 474),
  (36, .union 3706 490), (79, .union 3706 3587), (98, .union 3708 500), (24, .union 3968 456), (4, .union 3968 470),
  (36, .union 3968 476), (36, .union 3968 504), (22, .union 3968 3702), (2, .union 3969 420), (44, .union 3969 450),
  (37, .union 3970 396), (40, .union 3970 404), (54, .union 3972 424), (23, .union 3972 464), (15, .union 3974 385),
  (19, .union 3976 404), (58, .union 3976 418), (15, .union 3978 385), (15, .union 3980 385), (41, .union 3984 385),
  (36, .union 3984 438), (29, .union 3985 404), (29, .union 3985 464), (35, .union 3986 385), (15, .union 3988 385),
  (44, .union 3992 385), (42, .union 4000 385), (35, .union 4000 464), (13, .union 4001 396), (29, .union 4001 448),
  (44, .union 4002 385), (15, .union 4004 390), (15, .union 4008 390), (44, .union 4016 385), (34, .union 4032 394),
  (14, .union 4032 424), (29, .union 4032 432), (15, .union 4034 114), (44, .union 4036 385), (44, .union 4040 385),
  (15, .union 4048 385), (15, .union 4064 385), (128, .fixed 7 false), (128, .fixed 11 false), (128, .fixed 13 false),
  (308, .fixed 14 false), (128, .fixed 19 false), (128, .fixed 21 false), (308, .fixed 22 false), (128, .fixed 25 false),
  (308, .fixed 26 false), (308, .fixed 28 false), (128, .fixed 35 false), (128, .fixed 37 false), (308, .fixed 38 false),
  (128, .fixed 41 false), (308, .fixed 42 false), (308, .fixed 44 false), (128, .fixed 49 false), (308, .fixed 50 false),
  (308, .fixed 52 false), (308, .fixed 56 false), (128, .fixed 67 false), (128, .fixed 69 false), (308, .fixed 70 false),
  (128, .fixed 73 false), (308, .fixed 74 false), (308, .fixed 76 false), (128, .fixed 81 false), (308, .fixed 82 false),
  (308, .fixed 84 false), (308, .fixed 88 false), (128, .fixed 97 false), (308, .fixed 98 false), (308, .fixed 100 false),
  (308, .fixed 104 false), (308, .fixed 112 false), (36547, .fixed 385 true), (999, .known 4031), (999, .known 4063),
  (999, .known 4079), (999, .known 4087), (999, .known 4091), (999, .known 4093), (408, .known 4094),
  (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode15 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix15 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows15 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix15
    cardinalityTwelveSevenTiedPairTripleRows15 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode15
end UnionClosedBoundary.FiniteMask
