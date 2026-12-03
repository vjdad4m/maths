import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows26 : ShapeLPCombo 12 := [
  (25, .score 0), (17, .score 1), (16, .score 2), (4, .score 3), (4, .score 4),
  (3, .score 5), (3, .score 6), (18, .score 7), (10, .score 9), (20, .union 27 7),
  (59, .union 29 7), (40, .union 43 7), (51, .union 45 7), (25, .union 46 7), (51, .union 53 7),
  (65, .union 54 7), (77, .union 57 7), (118, .union 62 7), (33, .union 75 7), (62, .union 77 7),
  (23, .union 78 7), (59, .union 83 7), (44, .union 85 7), (138, .union 86 7), (174, .union 89 7),
  (22, .union 92 7), (2, .union 94 7), (112, .union 102 7), (24, .union 105 7), (6, .union 106 7),
  (26, .union 107 7), (134, .union 108 7), (56, .union 113 7), (134, .union 116 7), (84, .union 121 7),
  (201, .union 124 7), (3650, .union 385 7), (36, .union 385 27), (135, .union 385 30), (21, .union 385 43),
  (13, .union 385 45), (115, .union 385 46), (61, .union 385 51), (13, .union 385 53), (75, .union 385 54),
  (99, .union 385 57), (252, .union 385 58), (251, .union 385 60), (26, .union 385 75), (115, .union 385 78),
  (19, .union 385 85), (123, .union 385 87), (250, .union 385 90), (231, .union 385 92), (23, .union 385 93),
  (114, .union 385 94), (65, .union 385 99), (66, .union 385 101), (32, .union 385 102), (155, .union 385 105),
  (250, .union 385 106), (124, .union 385 108), (134, .union 385 114), (124, .union 385 116), (124, .union 391 113),
  (122, .union 391 114), (371, .union 391 120), (49, .union 393 7), (156, .union 394 7), (131, .union 396 7),
  (80, .union 401 7), (128, .union 402 7), (1, .union 402 101), (127, .union 404 7), (28, .union 404 393),
  (273, .union 408 7), (44, .union 409 7), (137, .union 410 385), (141, .union 412 385), (85, .union 417 7),
  (90, .union 418 385), (71, .union 418 391), (164, .union 420 7), (7, .union 422 385), (276, .union 424 7),
  (51, .union 425 7), (144, .union 426 385), (147, .union 428 385), (276, .union 432 7), (51, .union 433 7),
  (40, .union 434 7), (104, .union 434 385), (147, .union 436 385), (284, .union 440 7), (66, .union 441 7),
  (34, .union 441 122), (108, .union 442 7), (3, .union 442 385), (115, .union 444 7), (9, .union 449 7),
  (26, .union 449 402), (159, .union 450 7), (162, .union 452 7), (4, .union 454 404), (275, .union 456 7),
  (49, .union 457 7), (141, .union 458 385), (8, .union 460 7), (164, .union 460 385), (275, .union 464 7),
  (49, .union 465 7), (141, .union 466 385), (145, .union 468 385), (242, .union 472 7), (40, .union 472 385),
  (39, .union 473 124), (108, .union 474 7), (113, .union 476 7), (280, .union 480 7), (55, .union 481 7),
  (53, .union 482 7), (95, .union 482 385), (17, .union 484 7), (89, .union 484 385), (289, .union 488 7),
  (162, .union 489 7), (116, .union 490 7), (120, .union 492 385), (289, .union 496 7), (6, .union 497 7),
  (116, .union 498 385), (120, .union 500 385), (198, .union 504 7), (58, .union 504 385), (27, .union 504 390),
  (69, .union 506 7), (74, .union 508 7), (319, .union 3584 7), (11, .union 3584 385), (5, .union 3585 60),
  (181, .union 3585 391), (261, .union 3586 385), (32, .union 3587 385), (200, .union 3588 385), (65, .union 3588 391),
  (36, .union 3589 385), (40, .union 3590 385), (17, .union 3590 390), (137, .union 3591 385), (81, .union 3592 7),
  (296, .union 3592 391), (140, .union 3593 385), (266, .union 3594 385), (195, .union 3596 7), (94, .union 3598 385),
  (377, .union 3600 391), (173, .union 3601 7), (266, .union 3602 385), (102, .union 3604 7), (166, .union 3604 391),
  (1, .union 3604 440), (94, .union 3606 385), (384, .union 3608 7), (23, .union 3608 385), (146, .union 3609 385),
  (256, .union 3610 385), (260, .union 3612 385), (162, .union 3616 7), (4, .union 3616 393), (105, .union 3617 7),
  (75, .union 3617 3596), (273, .union 3618 385), (276, .union 3620 385), (52, .union 3621 385), (101, .union 3622 385),
  (374, .union 3624 7), (40, .union 3624 385), (154, .union 3625 385), (264, .union 3626 385), (268, .union 3628 385),
  (106, .union 3632 7), (307, .union 3632 385), (154, .union 3633 385), (264, .union 3634 385), (268, .union 3636 7),
  (430, .union 3640 7), (67, .union 3641 7), (46, .union 3641 386), (239, .union 3642 385), (244, .union 3644 385),
  (93, .union 3648 7), (6, .union 3648 110), (86, .union 3648 126), (43, .union 3648 385), (27, .union 3648 391),
  (126, .union 3648 3616), (178, .union 3649 7), (21, .union 3650 484), (274, .union 3652 391), (97, .union 3654 385),
  (411, .union 3656 391), (151, .union 3657 7), (227, .union 3658 7), (34, .union 3658 385), (265, .union 3660 391),
  (120, .union 3664 385), (291, .union 3664 391), (151, .union 3665 391), (261, .union 3666 7), (117, .union 3668 7),
  (148, .union 3668 385), (392, .union 3672 7), (18, .union 3672 3650), (109, .union 3673 7), (253, .union 3674 385),
  (241, .union 3676 385), (368, .union 3680 7), (176, .union 3680 391), (110, .union 3681 385), (49, .union 3681 391),
  (269, .union 3682 385), (273, .union 3684 385), (435, .union 3688 7), (54, .union 3689 7), (64, .union 3689 386),
  (245, .union 3690 385), (250, .union 3692 385), (245, .union 3696 7), (22, .union 3696 59), (143, .union 3696 385),
  (24, .union 3696 484), (2, .union 3696 3654), (94, .union 3697 122), (8, .union 3697 386), (16, .union 3697 388),
  (245, .union 3698 7), (250, .union 3700 385), (230, .union 3704 7), (207, .union 3704 385), (62, .union 3705 7),
  (123, .union 3706 7), (83, .union 3706 121), (211, .union 3708 7), (135, .union 3968 7), (25, .union 3968 61),
  (112, .union 3968 110), (23, .union 3968 124), (26, .union 3969 115), (3, .union 3970 110), (48, .union 3970 449),
  (72, .union 3970 3590), (53, .union 3971 3650), (110, .union 3972 3650), (18, .union 3972 3672), (291, .union 3976 7),
  (21, .union 3977 7), (29, .union 3977 109), (41, .union 3977 3616), (78, .union 3978 385), (83, .union 3980 385),
  (64, .union 3984 7), (19, .union 3984 91), (131, .union 3984 122), (49, .union 3984 385), (28, .union 3984 3650),
  (78, .union 3986 385), (83, .union 3988 385), (270, .union 3992 7), (42, .union 3993 7), (17, .union 3994 7),
  (22, .union 3996 7), (298, .union 4000 7), (26, .union 4002 7), (61, .union 4002 385), (92, .union 4004 7),
  (279, .union 4008 7), (122, .union 4009 7), (27, .union 4010 7), (33, .union 4012 7), (279, .union 4016 7),
  (345, .union 4017 7), (27, .union 4018 7), (33, .union 4020 7), (209, .union 4024 385), (36, .union 4024 388),
  (296, .union 4032 7), (34, .union 4034 3593), (50, .union 4034 3616), (89, .union 4036 385), (156, .union 4040 7),
  (120, .union 4040 385), (23, .union 4042 385), (20, .union 4044 7), (9, .union 4044 385), (276, .union 4048 7),
  (51, .union 4050 7), (29, .union 4052 7), (213, .union 4056 385), (28, .union 4056 396), (285, .union 4064 7),
  (84, .union 4066 7), (39, .union 4068 7), (202, .union 4072 385), (9, .union 4072 388), (41, .union 4072 3650),
  (29, .union 4080 117), (122, .union 4080 118), (59, .union 4080 385), (41, .union 4080 386), (101, .union 4088 385),
  (101, .union 4088 388), (20981, .fixed 7 true), (81, .fixed 11 false), (84, .fixed 13 false), (143, .fixed 14 false),
  (81, .fixed 19 false), (84, .fixed 21 false), (143, .fixed 22 false), (171, .fixed 25 false), (230, .fixed 26 false),
  (232, .fixed 28 false), (85, .fixed 35 false), (88, .fixed 37 false), (147, .fixed 38 false), (175, .fixed 41 false),
  (234, .fixed 42 false), (237, .fixed 44 false), (175, .fixed 49 false), (234, .fixed 50 false), (237, .fixed 52 false),
  (324, .fixed 56 false), (84, .fixed 67 false), (86, .fixed 69 false), (145, .fixed 70 false), (174, .fixed 73 false),
  (233, .fixed 74 false), (235, .fixed 76 false), (174, .fixed 81 false), (233, .fixed 82 false), (235, .fixed 84 false),
  (322, .fixed 88 false), (178, .fixed 97 false), (237, .fixed 98 false), (239, .fixed 100 false), (327, .fixed 104 false),
  (327, .fixed 112 false), (17662, .fixed 385 true), (249, .fixed 392 false), (249, .fixed 400 false), (253, .fixed 416 false),
  (251, .fixed 448 false), (1021, .known 4031), (1026, .known 4063), (1012, .known 4079), (1012, .known 4087),
  (725, .known 4091), (717, .known 4093), (523, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode26 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix26 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows26 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix26
    cardinalityTwelveSevenTiedPairTripleRows26 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode26
end UnionClosedBoundary.FiniteMask
