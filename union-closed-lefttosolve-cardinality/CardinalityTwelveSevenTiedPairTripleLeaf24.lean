import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows24 : ShapeLPCombo 12 := [
  (21, .score 0), (21, .score 1), (16, .score 2), (8, .score 3), (8, .score 4),
  (4, .score 5), (4, .score 6), (9, .score 7), (10, .score 9), (817, .union 27 7),
  (22, .union 43 7), (67, .union 45 7), (67, .union 46 7), (22, .union 51 7), (67, .union 53 7),
  (67, .union 54 7), (71, .union 57 7), (68, .union 57 27), (117, .union 58 7), (105, .union 60 7),
  (22, .union 75 7), (67, .union 77 7), (67, .union 78 7), (22, .union 83 7), (67, .union 85 7),
  (67, .union 86 7), (37, .union 89 7), (13, .union 89 29), (71, .union 90 7), (68, .union 90 27),
  (185, .union 92 7), (22, .union 99 7), (30, .union 99 27), (97, .union 102 7), (40, .union 105 27),
  (129, .union 105 31), (34, .union 106 7), (75, .union 106 27), (215, .union 108 7), (124, .union 113 7),
  (125, .union 114 7), (112, .union 121 7), (168, .union 124 7), (92, .union 389 7), (34, .union 390 7),
  (24, .union 390 27), (92, .union 393 7), (164, .union 394 7), (171, .union 396 27), (129, .union 401 7),
  (127, .union 402 7), (4, .union 402 60), (2, .union 402 120), (18, .union 405 120), (18, .union 406 120),
  (152, .union 408 27), (62, .union 409 7), (161, .union 412 7), (194, .union 417 7), (1, .union 418 387),
  (72, .union 418 393), (13, .union 418 396), (19, .union 420 7), (140, .union 420 27), (9, .union 420 401),
  (41, .union 420 410), (26, .union 421 396), (29, .union 421 408), (23, .union 422 58), (46, .union 424 7),
  (247, .union 424 27), (18, .union 424 398), (123, .union 425 7), (2, .union 425 120), (18, .union 425 420),
  (13, .union 426 420), (198, .union 428 7), (311, .union 432 7), (47, .union 433 7), (34, .union 433 404),
  (9, .union 434 7), (37, .union 436 30), (18, .union 436 397), (7, .union 436 410), (43, .union 436 434),
  (286, .union 440 7), (61, .union 441 404), (60, .union 442 436), (126, .union 444 7), (19, .union 449 7),
  (175, .union 449 27), (194, .union 450 7), (182, .union 452 27), (57, .union 452 410), (55, .union 453 120),
  (55, .union 454 120), (239, .union 456 7), (72, .union 456 27), (28, .union 457 7), (115, .union 457 116),
  (114, .union 458 404), (101, .union 460 7), (9, .union 460 29), (311, .union 464 7), (22, .union 465 7),
  (34, .union 466 7), (109, .union 466 465), (90, .union 468 434), (11, .union 468 465), (244, .union 472 7),
  (126, .union 476 7), (342, .union 480 27), (76, .union 481 60), (103, .union 482 7), (11, .union 482 468),
  (66, .union 482 481), (215, .union 484 7), (20, .union 484 114), (287, .union 488 7), (104, .union 489 7),
  (104, .union 490 7), (170, .union 492 27), (323, .union 496 7), (3, .union 497 7), (101, .union 497 31),
  (104, .union 498 31), (170, .union 500 7), (256, .union 504 7), (18, .union 504 27), (74, .union 508 7),
  (128, .union 3585 7), (29, .union 3585 120), (33, .union 3585 387), (31, .union 3585 402), (122, .union 3586 27),
  (1, .union 3586 442), (8, .union 3587 7), (25, .union 3587 114), (20, .union 3588 7), (2, .union 3588 27),
  (90, .union 3588 89), (35, .union 3588 390), (45, .union 3589 113), (10, .union 3589 387), (33, .union 3589 436),
  (17, .union 3590 7), (71, .union 3590 120), (198, .union 3592 7), (80, .union 3592 27), (61, .union 3592 433),
  (123, .union 3596 7), (12, .union 3596 481), (277, .union 3600 7), (21, .union 3600 101), (41, .union 3600 408),
  (100, .union 3601 116), (29, .union 3602 120), (3, .union 3602 408), (45, .union 3604 7), (60, .union 3604 106),
  (126, .union 3604 3594), (280, .union 3608 7), (30, .union 3609 7), (62, .union 3610 7), (126, .union 3612 7),
  (272, .union 3616 7), (97, .union 3616 27), (62, .union 3617 27), (28, .union 3617 458), (149, .union 3618 27),
  (47, .union 3618 3596), (268, .union 3620 27), (330, .union 3624 7), (26, .union 3624 401), (114, .union 3625 7),
  (30, .union 3625 3586), (122, .union 3626 3617), (209, .union 3628 27), (356, .union 3632 7), (109, .union 3633 418),
  (5, .union 3633 473), (2, .union 3634 387), (35, .union 3634 488), (30, .union 3634 3633), (88, .union 3636 7),
  (45, .union 3636 27), (76, .union 3636 3634), (16, .union 3640 29), (130, .union 3640 426), (89, .union 3640 460),
  (39, .union 3640 3621), (39, .union 3640 3622), (44, .union 3641 409), (5, .union 3642 7), (32, .union 3642 422),
  (7, .union 3642 472), (119, .union 3644 7), (272, .union 3648 7), (66, .union 3648 27), (31, .union 3648 31),
  (213, .union 3649 27), (26, .union 3650 481), (35, .union 3652 472), (37, .union 3652 3593), (76, .union 3652 3601),
  (76, .union 3652 3602), (39, .union 3653 3608), (39, .union 3654 3612), (356, .union 3656 7), (21, .union 3657 3626),
  (122, .union 3657 3650), (67, .union 3658 468), (76, .union 3658 3588), (88, .union 3660 7), (61, .union 3660 474),
  (39, .union 3660 3593), (22, .union 3660 3610), (356, .union 3664 7), (30, .union 3665 27), (49, .union 3665 3596),
  (65, .union 3665 3650), (88, .union 3666 7), (56, .union 3666 408), (209, .union 3668 27), (313, .union 3672 7),
  (44, .union 3673 3652), (44, .union 3674 3588), (93, .union 3676 7), (387, .union 3680 7), (6, .union 3680 27),
  (187, .union 3681 27), (187, .union 3682 27), (252, .union 3684 27), (305, .union 3688 7), (51, .union 3688 27),
  (94, .union 3689 7), (14, .union 3690 7), (80, .union 3690 31), (170, .union 3692 7), (356, .union 3696 7),
  (94, .union 3697 7), (94, .union 3698 7), (39, .union 3700 7), (131, .union 3700 27), (290, .union 3704 7),
  (56, .union 3708 7), (386, .union 3968 7), (179, .union 3969 31), (179, .union 3970 27), (245, .union 3972 27),
  (349, .union 3976 7), (85, .union 3977 7), (85, .union 3978 7), (74, .union 3980 7), (86, .union 3980 27),
  (262, .union 3984 7), (86, .union 3984 27), (85, .union 3985 7), (85, .union 3986 7), (161, .union 3988 7),
  (264, .union 3992 7), (58, .union 3992 27), (47, .union 3996 7), (49, .union 4000 7), (344, .union 4000 27),
  (135, .union 4001 7), (135, .union 4002 7), (211, .union 4004 7), (331, .union 4008 7), (18, .union 4009 7),
  (18, .union 4010 7), (103, .union 4012 7), (331, .union 4016 7), (18, .union 4017 7), (18, .union 4018 7),
  (103, .union 4020 7), (239, .union 4024 27), (49, .union 4032 7), (344, .union 4032 27), (135, .union 4033 7),
  (135, .union 4034 7), (211, .union 4036 7), (331, .union 4040 7), (18, .union 4041 7), (18, .union 4042 7),
  (103, .union 4044 7), (331, .union 4048 7), (18, .union 4049 7), (18, .union 4050 7), (103, .union 4052 7),
  (239, .union 4056 27), (381, .union 4064 7), (65, .union 4065 7), (9, .union 4065 120), (74, .union 4066 7),
  (160, .union 4068 7), (76, .union 4072 101), (24, .union 4072 109), (24, .union 4072 110), (18, .union 4072 468),
  (50, .union 4072 3594), (44, .union 4072 3609), (16, .union 4072 3610), (17, .union 4072 3618), (26, .union 4072 3676),
  (24, .union 4080 117), (24, .union 4080 118), (55, .union 4080 473), (100, .union 4080 3593), (67, .union 4080 3602),
  (26, .union 4080 3609), (112, .union 4088 122), (69, .union 4088 3586), (19667, .fixed 7 true), (58, .fixed 11 false),
  (93, .fixed 13 false), (93, .fixed 14 false), (58, .fixed 19 false), (93, .fixed 21 false), (93, .fixed 22 false),
  (149, .fixed 25 false), (149, .fixed 26 false), (6986, .fixed 27 true), (184, .fixed 28 false), (81, .fixed 35 false),
  (117, .fixed 37 false), (117, .fixed 38 false), (173, .fixed 41 false), (173, .fixed 42 false), (208, .fixed 44 false),
  (173, .fixed 49 false), (173, .fixed 50 false), (208, .fixed 52 false), (264, .fixed 56 false), (81, .fixed 67 false),
  (117, .fixed 69 false), (117, .fixed 70 false), (173, .fixed 73 false), (173, .fixed 74 false), (208, .fixed 76 false),
  (173, .fixed 81 false), (173, .fixed 82 false), (208, .fixed 84 false), (264, .fixed 88 false), (196, .fixed 97 false),
  (196, .fixed 98 false), (231, .fixed 100 false), (287, .fixed 104 false), (287, .fixed 112 false), (192, .fixed 385 false),
  (192, .fixed 386 false), (227, .fixed 388 false), (283, .fixed 392 false), (283, .fixed 400 false), (307, .fixed 416 false),
  (307, .fixed 448 false), (328, .fixed 3584 false), (1002, .known 4031), (1002, .known 4063), (925, .known 4079),
  (925, .known 4087), (741, .known 4091), (625, .known 4093), (625, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode24 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix24 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows24 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix24
    cardinalityTwelveSevenTiedPairTripleRows24 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode24
end UnionClosedBoundary.FiniteMask
