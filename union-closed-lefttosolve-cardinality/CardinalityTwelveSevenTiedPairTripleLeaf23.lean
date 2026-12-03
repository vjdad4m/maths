import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows23 : ShapeLPCombo 12 := [
  (177, .score 0), (177, .score 1), (177, .score 2), (57, .score 3), (57, .score 4),
  (57, .score 5), (57, .score 6), (114, .score 7), (127, .score 9), (224, .union 59 7),
  (1528, .union 60 7), (224, .union 61 7), (154, .union 62 7), (1682, .union 90 7), (224, .union 91 7),
  (70, .union 92 62), (131, .union 93 57), (224, .union 94 7), (341, .union 105 60), (93, .union 105 93),
  (37, .union 106 7), (565, .union 106 89), (224, .union 107 7), (1870, .union 108 7), (294, .union 113 7),
  (1836, .union 114 7), (1548, .union 121 7), (1548, .union 122 7), (641, .union 124 7), (649, .union 387 7),
  (452, .union 390 7), (298, .union 393 92), (1870, .union 394 7), (261, .union 396 7), (1264, .union 396 105),
  (1601, .union 401 7), (530, .union 404 7), (2953, .union 408 7), (565, .union 410 404), (435, .union 412 7),
  (117, .union 412 389), (224, .union 412 397), (224, .union 412 405), (1870, .union 417 7), (261, .union 420 7),
  (171, .union 420 105), (872, .union 420 120), (187, .union 422 90), (2953, .union 424 7), (435, .union 425 7),
  (179, .union 425 58), (688, .union 428 409), (565, .union 428 425), (2953, .union 432 7), (345, .union 433 396),
  (548, .union 433 412), (565, .union 433 420), (435, .union 434 7), (365, .union 436 89), (2854, .union 440 7),
  (19, .union 441 7), (351, .union 441 116), (1000, .union 442 7), (1000, .union 444 7), (355, .union 449 92),
  (1100, .union 450 7), (1030, .union 452 7), (205, .union 453 57), (19, .union 453 440), (37, .union 454 422),
  (2953, .union 456 7), (147, .union 457 421), (565, .union 457 452), (224, .union 458 395), (224, .union 458 419),
  (295, .union 458 428), (435, .union 460 7), (548, .union 460 418), (565, .union 460 458), (2953, .union 464 7),
  (33, .union 465 114), (341, .union 465 450), (224, .union 465 451), (1274, .union 466 113), (435, .union 468 7),
  (93, .union 468 393), (77, .union 468 421), (107, .union 468 441), (836, .union 468 457), (2873, .union 472 7),
  (1000, .union 473 116), (1000, .union 474 7), (1000, .union 476 7), (2953, .union 480 7), (435, .union 481 7),
  (137, .union 481 387), (428, .union 481 450), (274, .union 481 452), (274, .union 481 466), (224, .union 484 406),
  (291, .union 484 449), (528, .union 484 482), (2653, .union 488 7), (220, .union 488 113), (1000, .union 489 7),
  (1000, .union 490 7), (220, .union 492 7), (780, .union 492 409), (2873, .union 496 7), (656, .union 497 7),
  (1000, .union 498 7), (344, .union 500 7), (2565, .union 504 7), (444, .union 505 7), (224, .union 506 7),
  (1096, .union 508 7), (863, .union 3585 7), (669, .union 3585 389), (224, .union 3585 403), (505, .union 3585 484),
  (369, .union 3586 425), (250, .union 3586 441), (702, .union 3587 7), (384, .union 3588 393), (950, .union 3588 465),
  (484, .union 3590 434), (2736, .union 3592 7), (519, .union 3592 116), (90, .union 3592 433), (983, .union 3594 410),
  (1097, .union 3596 58), (2736, .union 3600 7), (187, .union 3600 454), (421, .union 3600 500), (1097, .union 3601 402),
  (81, .union 3602 113), (1016, .union 3602 120), (930, .union 3602 3596), (80, .union 3604 409), (825, .union 3604 3593),
  (578, .union 3608 7), (405, .union 3608 404), (1184, .union 3608 426), (1184, .union 3608 436), (530, .union 3609 7),
  (930, .union 3609 3586), (1565, .union 3610 7), (1460, .union 3612 7), (105, .union 3612 3609), (2736, .union 3616 7),
  (334, .union 3616 390), (40, .union 3616 401), (234, .union 3616 500), (1494, .union 3618 57), (236, .union 3618 402),
  (293, .union 3620 3593), (930, .union 3620 3601), (3351, .union 3624 7), (593, .union 3625 58), (637, .union 3625 3588),
  (783, .union 3626 7), (590, .union 3626 418), (1268, .union 3628 106), (298, .union 3628 3618), (585, .union 3632 7),
  (1094, .union 3632 393), (1184, .union 3632 449), (1349, .union 3633 7), (635, .union 3634 7), (930, .union 3634 3617),
  (1565, .union 3636 7), (3130, .union 3640 7), (876, .union 3641 7), (876, .union 3642 7), (876, .union 3644 7),
  (2094, .union 3648 7), (224, .union 3648 109), (224, .union 3648 115), (224, .union 3648 118), (578, .union 3648 120),
  (642, .union 3649 7), (1147, .union 3649 92), (344, .union 3650 497), (930, .union 3652 3594), (461, .union 3652 3617),
  (3351, .union 3656 7), (636, .union 3657 3652), (731, .union 3658 418), (834, .union 3658 3604), (783, .union 3660 7),
  (488, .union 3660 3632), (294, .union 3660 3657), (3351, .union 3664 7), (783, .union 3665 7), (259, .union 3665 3586),
  (524, .union 3665 3589), (391, .union 3666 3617), (940, .union 3668 89), (3130, .union 3672 7), (876, .union 3673 7),
  (876, .union 3674 7), (876, .union 3676 7), (2875, .union 3680 7), (40, .union 3680 57), (40, .union 3680 449),
  (178, .union 3680 3589), (218, .union 3680 3590), (290, .union 3681 3588), (1174, .union 3681 3666), (350, .union 3682 127),
  (217, .union 3682 3633), (1259, .union 3684 7), (114, .union 3684 3594), (192, .union 3684 3626), (3130, .union 3688 7),
  (876, .union 3689 7), (876, .union 3690 7), (876, .union 3692 7), (3130, .union 3696 7), (876, .union 3697 7),
  (876, .union 3698 7), (876, .union 3700 7), (3261, .union 3704 7), (976, .union 3706 7), (967, .union 3708 7),
  (3311, .union 3968 7), (40, .union 3968 3625), (224, .union 3969 117), (537, .union 3969 402), (804, .union 3969 3620),
  (224, .union 3970 110), (487, .union 3970 120), (229, .union 3970 401), (625, .union 3970 3668), (823, .union 3972 7),
  (244, .union 3972 3617), (498, .union 3972 3650), (3130, .union 3976 7), (876, .union 3977 7), (876, .union 3978 7),
  (876, .union 3980 7), (3130, .union 3984 7), (876, .union 3985 7), (876, .union 3986 7), (876, .union 3988 7),
  (2682, .union 3992 7), (943, .union 3994 7), (365, .union 3996 7), (3130, .union 4000 7), (876, .union 4001 7),
  (876, .union 4002 7), (876, .union 4004 7), (2682, .union 4008 7), (550, .union 4010 7), (2682, .union 4016 7),
  (195, .union 4018 7), (907, .union 4024 124), (101, .union 4024 3681), (998, .union 4024 3682), (3130, .union 4032 7),
  (876, .union 4033 7), (876, .union 4034 7), (876, .union 4036 7), (2682, .union 4040 7), (2682, .union 4048 7),
  (224, .union 4056 398), (599, .union 4056 3593), (1184, .union 4056 3650), (2682, .union 4064 7), (370, .union 4072 404),
  (453, .union 4072 3586), (311, .union 4072 3593), (238, .union 4072 3649), (635, .union 4072 3657), (164, .union 4080 434),
  (240, .union 4080 458), (1020, .union 4080 482), (288, .union 4080 3604), (295, .union 4080 3625), (365, .union 4088 426),
  (465, .union 4088 434), (274, .union 4088 441), (176623, .fixed 7 true), (1120, .fixed 11 false), (1120, .fixed 13 false),
  (1120, .fixed 14 false), (1120, .fixed 19 false), (1120, .fixed 21 false), (1120, .fixed 22 false), (1963, .fixed 25 false),
  (1963, .fixed 26 false), (786, .fixed 27 false), (1963, .fixed 28 false), (786, .fixed 29 false), (786, .fixed 30 false),
  (1120, .fixed 35 false), (1120, .fixed 37 false), (1120, .fixed 38 false), (1963, .fixed 41 false), (1963, .fixed 42 false),
  (786, .fixed 43 false), (1963, .fixed 44 false), (786, .fixed 45 false), (786, .fixed 46 false), (1963, .fixed 49 false),
  (1963, .fixed 50 false), (786, .fixed 51 false), (1963, .fixed 52 false), (786, .fixed 53 false), (786, .fixed 54 false),
  (2806, .fixed 56 false), (1120, .fixed 67 false), (1120, .fixed 69 false), (1120, .fixed 70 false), (1963, .fixed 73 false),
  (1963, .fixed 74 false), (786, .fixed 75 false), (1963, .fixed 76 false), (786, .fixed 77 false), (786, .fixed 78 false),
  (1963, .fixed 81 false), (1963, .fixed 82 false), (786, .fixed 83 false), (1963, .fixed 84 false), (786, .fixed 85 false),
  (786, .fixed 86 false), (2806, .fixed 88 false), (1963, .fixed 97 false), (1963, .fixed 98 false), (786, .fixed 99 false),
  (1963, .fixed 100 false), (786, .fixed 101 false), (786, .fixed 102 false), (2806, .fixed 104 false), (2806, .fixed 112 false),
  (1963, .fixed 385 false), (1963, .fixed 386 false), (1963, .fixed 388 false), (2806, .fixed 392 false), (2806, .fixed 400 false),
  (2806, .fixed 416 false), (2806, .fixed 448 false), (3110, .fixed 3584 false), (9692, .known 4031), (9692, .known 4063),
  (9692, .known 4079), (9692, .known 4087), (6923, .known 4091), (6923, .known 4093), (6923, .known 4094),
  (12000, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode23 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix23 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows23 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix23
    cardinalityTwelveSevenTiedPairTripleRows23 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode23
end UnionClosedBoundary.FiniteMask
