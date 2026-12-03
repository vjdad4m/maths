import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows8 : ShapeLPCombo 12 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (7, .score 3), (9, .score 4),
  (7, .score 5), (6, .score 6), (20, .score 7), (20, .score 9), (58, .union 94 55),
  (22, .union 107 31), (29, .union 391 55), (106, .union 391 59), (15, .union 391 61), (119, .union 391 62),
  (128, .union 391 91), (128, .union 391 93), (119, .union 391 103), (121, .union 391 109), (150, .union 391 110),
  (89, .union 391 115), (127, .union 391 117), (128, .union 391 118), (159, .union 391 121), (159, .union 391 122),
  (159, .union 391 124), (48, .union 395 391), (17, .union 401 395), (25, .union 402 396), (38, .union 404 397),
  (55, .union 405 391), (21, .union 406 391), (13, .union 406 394), (50, .union 408 391), (66, .union 409 391),
  (21, .union 409 403), (87, .union 412 391), (11, .union 417 396), (11, .union 418 398), (40, .union 419 391),
  (4, .union 419 401), (34, .union 419 403), (8, .union 422 391), (171, .union 424 391), (99, .union 425 402),
  (11, .union 426 425), (87, .union 434 391), (87, .union 436 391), (119, .union 440 391), (27, .union 450 401),
  (87, .union 450 433), (38, .union 451 391), (31, .union 452 61), (16, .union 452 402), (37, .union 454 428),
  (64, .union 456 61), (119, .union 457 391), (40, .union 458 391), (9, .union 458 420), (69, .union 458 422),
  (57, .union 460 401), (61, .union 460 410), (78, .union 464 421), (94, .union 465 391), (96, .union 466 391),
  (11, .union 468 390), (27, .union 468 453), (67, .union 472 391), (60, .union 472 418), (11, .union 473 391),
  (11, .union 476 391), (40, .union 480 397), (38, .union 481 115), (69, .union 481 404), (12, .union 481 426),
  (40, .union 484 391), (35, .union 488 401), (38, .union 488 404), (38, .union 492 391), (68, .union 496 393),
  (5, .union 497 402), (5, .union 497 482), (11, .union 498 449), (11, .union 500 490), (48, .union 504 391),
  (130, .union 3585 394), (59, .union 3585 417), (43, .union 3585 449), (95, .union 3586 393), (130, .union 3586 432),
  (7, .union 3586 468), (138, .union 3587 391), (153, .union 3588 391), (53, .union 3588 420), (27, .union 3588 426),
  (58, .union 3589 420), (104, .union 3589 456), (44, .union 3590 496), (8, .union 3591 61), (259, .union 3592 391),
  (95, .union 3593 391), (56, .union 3593 3590), (30, .union 3594 109), (4, .union 3594 387), (42, .union 3594 391),
  (41, .union 3595 432), (27, .union 3596 31), (67, .union 3596 398), (72, .union 3597 391), (59, .union 3598 396),
  (235, .union 3600 391), (5, .union 3600 401), (171, .union 3601 391), (110, .union 3602 452), (30, .union 3602 3598),
  (62, .union 3603 3590), (115, .union 3604 480), (43, .union 3604 3593), (13, .union 3604 3594), (38, .union 3605 391),
  (25, .union 3605 3587), (62, .union 3606 391), (119, .union 3608 79), (15, .union 3608 390), (63, .union 3608 418),
  (7, .union 3608 488), (43, .union 3610 3609), (47, .union 3612 417), (53, .union 3612 453), (109, .union 3616 47),
  (129, .union 3616 107), (20, .union 3616 394), (100, .union 3617 389), (57, .union 3617 3610), (13, .union 3618 59),
  (96, .union 3618 87), (16, .union 3618 449), (49, .union 3618 451), (7, .union 3618 453), (14, .union 3618 488),
  (21, .union 3619 406), (38, .union 3620 389), (101, .union 3620 449), (56, .union 3620 3619), (46, .union 3621 417),
  (38, .union 3622 420), (100, .union 3624 464), (113, .union 3624 482), (12, .union 3624 3621), (46, .union 3625 408),
  (29, .union 3625 418), (52, .union 3625 3622), (31, .union 3626 3621), (92, .union 3628 390), (70, .union 3632 94),
  (133, .union 3632 387), (96, .union 3633 3626), (4, .union 3634 3633), (69, .union 3636 396), (75, .union 3640 408),
  (50, .union 3640 468), (12, .union 3640 3619), (11, .union 3648 119), (48, .union 3648 126), (148, .union 3648 391),
  (15, .union 3648 496), (43, .union 3648 3591), (72, .union 3649 428), (35, .union 3649 3628), (96, .union 3649 3634),
  (78, .union 3650 484), (18, .union 3650 3597), (100, .union 3651 391), (203, .union 3652 391), (100, .union 3653 3594),
  (31, .union 3654 3602), (38, .union 3654 3617), (31, .union 3654 3636), (235, .union 3656 391), (138, .union 3657 391),
  (138, .union 3658 391), (138, .union 3660 391), (212, .union 3664 391), (111, .union 3665 391), (111, .union 3666 391),
  (111, .union 3668 391), (38, .union 3672 111), (48, .union 3672 125), (5, .union 3672 420), (57, .union 3672 450),
  (12, .union 3676 3650), (235, .union 3680 391), (138, .union 3681 391), (138, .union 3682 391), (138, .union 3684 391),
  (11, .union 3688 95), (48, .union 3688 123), (61, .union 3688 426), (1, .union 3688 465), (11, .union 3688 474),
  (26, .union 3696 410), (18, .union 3696 480), (49, .union 3696 3595), (57, .union 3696 3609), (12, .union 3968 395),
  (50, .union 3968 454), (57, .union 3968 488), (43, .union 3968 3650), (14, .union 3969 452), (38, .union 3969 489),
  (25, .union 3970 480), (27, .union 3970 490), (18, .union 3972 424), (28, .union 3972 456), (5, .union 3972 3594),
  (38, .union 3976 31), (52, .union 3976 3650), (19, .union 3984 390), (43, .union 3984 3688), (89, .union 4000 391),
  (4, .union 4001 391), (100, .union 4032 3596), (188, .fixed 7 false), (209, .fixed 11 false), (209, .fixed 13 false),
  (209, .fixed 14 false), (163, .fixed 15 false), (194, .fixed 19 false), (194, .fixed 21 false), (194, .fixed 22 false),
  (145, .fixed 23 false), (214, .fixed 25 false), (214, .fixed 26 false), (171, .fixed 27 false), (214, .fixed 28 false),
  (171, .fixed 29 false), (171, .fixed 30 false), (209, .fixed 35 false), (209, .fixed 37 false), (209, .fixed 38 false),
  (163, .fixed 39 false), (229, .fixed 41 false), (229, .fixed 42 false), (189, .fixed 43 false), (229, .fixed 44 false),
  (189, .fixed 45 false), (189, .fixed 46 false), (214, .fixed 49 false), (214, .fixed 50 false), (171, .fixed 51 false),
  (214, .fixed 52 false), (171, .fixed 53 false), (171, .fixed 54 false), (235, .fixed 56 false), (197, .fixed 57 false),
  (197, .fixed 58 false), (197, .fixed 60 false), (214, .fixed 67 false), (214, .fixed 69 false), (214, .fixed 70 false),
  (171, .fixed 71 false), (235, .fixed 73 false), (235, .fixed 74 false), (197, .fixed 75 false), (235, .fixed 76 false),
  (197, .fixed 77 false), (197, .fixed 78 false), (220, .fixed 81 false), (220, .fixed 82 false), (178, .fixed 83 false),
  (220, .fixed 84 false), (178, .fixed 85 false), (178, .fixed 86 false), (240, .fixed 88 false), (204, .fixed 89 false),
  (204, .fixed 90 false), (204, .fixed 92 false), (235, .fixed 97 false), (235, .fixed 98 false), (197, .fixed 99 false),
  (235, .fixed 100 false), (197, .fixed 101 false), (197, .fixed 102 false), (255, .fixed 104 false), (223, .fixed 105 false),
  (223, .fixed 106 false), (223, .fixed 108 false), (240, .fixed 112 false), (204, .fixed 113 false), (204, .fixed 114 false),
  (204, .fixed 116 false), (230, .fixed 120 false), (188, .fixed 385 false), (188, .fixed 386 false), (188, .fixed 388 false),
  (6778, .fixed 391 true), (209, .fixed 392 false), (194, .fixed 400 false), (209, .fixed 416 false), (214, .fixed 448 false),
  (263, .fixed 3584 false), (954, .known 4031), (935, .known 4063), (887, .known 4079), (935, .known 4087),
  (868, .known 4091), (868, .known 4093), (868, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode8 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix8 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows8 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix8
    cardinalityTwelveSevenTiedPairTripleRows8 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode8
end UnionClosedBoundary.FiniteMask
