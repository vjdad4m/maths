import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows12 : ShapeLPCombo 12 := [
  (16, .score 0), (16, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (5, .score 5), (5, .score 6), (16, .score 7), (14, .score 9), (52, .union 29 15),
  (4, .union 45 15), (68, .union 61 15), (68, .union 62 15), (7, .union 71 29), (4, .union 75 27),
  (7, .union 77 15), (66, .union 93 15), (66, .union 94 15), (8, .union 103 15), (32, .union 107 27),
  (74, .union 109 15), (31, .union 115 15), (26, .union 122 15), (186, .union 124 15), (68, .union 387 15),
  (89, .union 393 15), (15, .union 393 45), (45, .union 396 113), (330, .union 403 15), (81, .union 403 114),
  (245, .union 403 116), (239, .union 403 120), (135, .union 403 390), (24, .union 403 393), (92, .union 404 46),
  (61, .union 404 113), (23, .union 404 403), (50, .union 406 398), (101, .union 408 403), (20, .union 408 405),
  (42, .union 409 113), (42, .union 410 403), (51, .union 412 397), (112, .union 417 403), (27, .union 418 30),
  (60, .union 420 15), (5, .union 420 401), (168, .union 420 403), (98, .union 421 403), (204, .union 424 15),
  (10, .union 424 401), (90, .union 425 403), (24, .union 426 403), (171, .union 428 403), (224, .union 432 15),
  (2, .union 432 45), (15, .union 433 408), (46, .union 434 412), (62, .union 436 114), (10, .union 436 405),
  (162, .union 440 403), (71, .union 444 15), (29, .union 449 15), (83, .union 450 43), (28, .union 450 403),
  (14, .union 451 15), (40, .union 452 71), (191, .union 452 403), (77, .union 453 403), (18, .union 453 405),
  (17, .union 454 396), (64, .union 454 449), (225, .union 456 15), (88, .union 457 403), (88, .union 458 403),
  (224, .union 464 15), (87, .union 465 15), (87, .union 466 403), (35, .union 468 15), (44, .union 468 433),
  (43, .union 468 434), (55, .union 472 15), (105, .union 472 403), (68, .union 476 15), (263, .union 480 15),
  (4, .union 481 75), (128, .union 481 394), (135, .union 482 403), (36, .union 484 15), (151, .union 484 403),
  (4, .union 484 408), (38, .union 485 121), (38, .union 486 15), (171, .union 488 403), (29, .union 489 15),
  (29, .union 490 15), (125, .union 492 403), (207, .union 496 15), (28, .union 497 15), (28, .union 498 15),
  (124, .union 500 15), (115, .union 504 15), (18, .union 3585 23), (51, .union 3585 29), (158, .union 3585 403),
  (111, .union 3586 15), (17, .union 3586 23), (3, .union 3586 396), (37, .union 3586 402), (14, .union 3587 454),
  (293, .union 3588 403), (155, .union 3590 403), (16, .union 3590 419), (53, .union 3592 15), (234, .union 3592 403),
  (163, .union 3593 403), (145, .union 3594 403), (245, .union 3596 403), (72, .union 3597 403), (72, .union 3598 403),
  (248, .union 3600 15), (26, .union 3600 412), (12, .union 3600 468), (162, .union 3602 403), (36, .union 3604 114),
  (12, .union 3604 396), (61, .union 3604 449), (27, .union 3604 460), (76, .union 3604 3587), (8, .union 3605 403),
  (55, .union 3605 3586), (71, .union 3606 403), (67, .union 3608 15), (59, .union 3608 78), (12, .union 3608 396),
  (98, .union 3608 422), (49, .union 3609 460), (38, .union 3610 15), (101, .union 3612 45), (57, .union 3612 46),
  (223, .union 3616 15), (89, .union 3616 39), (12, .union 3616 3609), (8, .union 3617 27), (50, .union 3617 401),
  (55, .union 3618 15), (16, .union 3618 23), (89, .union 3618 78), (47, .union 3618 408), (3, .union 3618 481),
  (32, .union 3619 113), (292, .union 3620 403), (55, .union 3621 417), (35, .union 3621 468), (25, .union 3622 71),
  (92, .union 3622 389), (11, .union 3622 3617), (74, .union 3624 75), (17, .union 3624 404), (65, .union 3624 426),
  (54, .union 3624 450), (62, .union 3625 401), (7, .union 3626 424), (111, .union 3626 3617), (83, .union 3628 30),
  (90, .union 3628 402), (10, .union 3628 449), (24, .union 3628 3610), (283, .union 3632 15), (117, .union 3633 15),
  (31, .union 3634 433), (74, .union 3634 436), (12, .union 3634 3624), (141, .union 3636 77), (15, .union 3636 3617),
  (1, .union 3636 3618), (57, .union 3636 3625), (14, .union 3637 403), (96, .union 3640 15), (9, .union 3640 45),
  (52, .union 3644 118), (16, .union 3644 121), (24, .union 3644 436), (74, .union 3648 15), (249, .union 3648 403),
  (208, .union 3649 15), (92, .union 3650 460), (38, .union 3650 488), (78, .union 3650 3640), (29, .union 3651 403),
  (290, .union 3652 403), (125, .union 3653 403), (125, .union 3654 403), (281, .union 3656 403), (116, .union 3657 403),
  (116, .union 3658 403), (11, .union 3660 396), (1, .union 3660 405), (3, .union 3660 3586), (3, .union 3660 3589),
  (162, .union 3660 3601), (8, .union 3660 3605), (16, .union 3660 3617), (281, .union 3664 15), (53, .union 3665 15),
  (62, .union 3665 403), (115, .union 3666 15), (52, .union 3668 15), (159, .union 3668 403), (201, .union 3672 403),
  (96, .union 3676 396), (329, .union 3680 403), (168, .union 3681 15), (3, .union 3681 125), (171, .union 3682 403),
  (249, .union 3684 15), (18, .union 3684 45), (61, .union 3685 3624), (61, .union 3686 118), (3, .union 3688 126),
  (42, .union 3688 389), (140, .union 3688 418), (24, .union 3688 484), (50, .union 3689 121), (32, .union 3690 122),
  (5, .union 3690 424), (6, .union 3690 3644), (7, .union 3690 3660), (113, .union 3692 117), (47, .union 3692 122),
  (1, .union 3692 398), (257, .union 3696 15), (49, .union 3697 15), (49, .union 3698 15), (160, .union 3700 15),
  (149, .union 3704 15), (245, .union 3968 15), (21, .union 3968 3640), (16, .union 3969 71), (32, .union 3969 103),
  (49, .union 3969 3688), (97, .union 3970 15), (146, .union 3972 15), (40, .union 3972 109), (7, .union 3972 3628),
  (38, .union 3976 15), (114, .union 3976 110), (31, .union 3976 3604), (75, .union 3980 403), (182, .union 3984 15),
  (74, .union 3988 15), (63, .union 3992 15), (239, .union 4000 15), (28, .union 4001 15), (28, .union 4002 15),
  (139, .union 4004 15), (128, .union 4008 15), (127, .union 4016 403), (236, .union 4032 15), (25, .union 4033 15),
  (25, .union 4034 15), (136, .union 4036 15), (125, .union 4040 15), (124, .union 4048 403), (76, .union 4064 403),
  (56, .union 4064 3589), (19, .union 4064 3594), (38, .union 4064 3621), (62, .union 4068 3589), (50, .union 4072 3589),
  (48, .union 4080 403), (116, .fixed 7 false), (111, .fixed 11 false), (163, .fixed 13 false), (163, .fixed 14 false),
  (8398, .fixed 15 true), (110, .fixed 19 false), (162, .fixed 21 false), (162, .fixed 22 false), (157, .fixed 25 false),
  (157, .fixed 26 false), (209, .fixed 28 false), (141, .fixed 35 false), (193, .fixed 37 false), (193, .fixed 38 false),
  (187, .fixed 41 false), (187, .fixed 42 false), (239, .fixed 44 false), (187, .fixed 49 false), (187, .fixed 50 false),
  (82, .fixed 51 false), (239, .fixed 52 false), (149, .fixed 53 false), (149, .fixed 54 false), (234, .fixed 56 false),
  (142, .fixed 57 false), (142, .fixed 58 false), (209, .fixed 60 false), (139, .fixed 67 false), (191, .fixed 69 false),
  (191, .fixed 70 false), (186, .fixed 73 false), (186, .fixed 74 false), (238, .fixed 76 false), (185, .fixed 81 false),
  (185, .fixed 82 false), (80, .fixed 83 false), (237, .fixed 84 false), (147, .fixed 85 false), (147, .fixed 86 false),
  (232, .fixed 88 false), (140, .fixed 89 false), (140, .fixed 90 false), (207, .fixed 92 false), (216, .fixed 97 false),
  (216, .fixed 98 false), (119, .fixed 99 false), (268, .fixed 100 false), (186, .fixed 101 false), (186, .fixed 102 false),
  (263, .fixed 104 false), (180, .fixed 105 false), (180, .fixed 106 false), (246, .fixed 108 false), (262, .fixed 112 false),
  (176, .fixed 385 false), (176, .fixed 386 false), (228, .fixed 388 false), (223, .fixed 392 false), (222, .fixed 400 false),
  (8109, .fixed 403 true), (253, .fixed 416 false), (251, .fixed 448 false), (299, .fixed 3584 false), (979, .known 4031),
  (984, .known 4063), (884, .known 4079), (886, .known 4087), (903, .known 4091), (732, .known 4093),
  (732, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode12 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix12 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows12 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix12
    cardinalityTwelveSevenTiedPairTripleRows12 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode12
end UnionClosedBoundary.FiniteMask
