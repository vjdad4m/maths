import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows11 : ShapeLPCombo 12 := [
  (135, .score 0), (135, .score 1), (135, .score 2), (135, .score 3), (54, .score 4),
  (54, .score 5), (54, .score 6), (101, .score 7), (197, .score 9), (448, .union 29 15),
  (81, .union 30 15), (27, .union 39 15), (502, .union 46 15), (356, .union 55 15), (356, .union 59 15),
  (356, .union 61 15), (356, .union 62 15), (529, .union 77 15), (356, .union 87 15), (356, .union 91 15),
  (356, .union 93 15), (356, .union 94 15), (356, .union 103 15), (356, .union 107 15), (356, .union 109 15),
  (356, .union 110 15), (1240, .union 115 15), (53, .union 118 15), (1240, .union 121 15), (1318, .union 393 15),
  (78, .union 393 29), (445, .union 395 113), (445, .union 397 113), (696, .union 401 15), (272, .union 401 390),
  (272, .union 401 394), (194, .union 401 396), (712, .union 404 39), (1717, .union 408 15), (272, .union 408 390),
  (1651, .union 417 15), (242, .union 417 390), (272, .union 417 396), (30, .union 418 391), (173, .union 418 396),
  (762, .union 420 15), (446, .union 424 75), (272, .union 424 387), (99, .union 424 390), (1804, .union 432 15),
  (685, .union 432 27), (425, .union 432 75), (494, .union 433 390), (1375, .union 434 15), (521, .union 435 424),
  (425, .union 436 394), (781, .union 440 30), (933, .union 440 389), (500, .union 441 114), (273, .union 441 436),
  (547, .union 444 15), (16, .union 449 390), (1918, .union 450 15), (272, .union 450 393), (495, .union 452 15),
  (256, .union 452 71), (186, .union 456 27), (369, .union 456 46), (272, .union 456 389), (272, .union 456 390),
  (2773, .union 464 15), (342, .union 464 77), (128, .union 465 45), (971, .union 465 394), (518, .union 465 396),
  (454, .union 466 23), (463, .union 466 78), (415, .union 466 391), (204, .union 467 15), (570, .union 467 442),
  (445, .union 468 398), (252, .union 468 435), (184, .union 470 71), (154, .union 470 449), (299, .union 470 456),
  (748, .union 472 15), (346, .union 472 29), (105, .union 473 114), (619, .union 473 116), (50, .union 473 402),
  (1762, .union 480 15), (431, .union 480 71), (744, .union 481 45), (417, .union 482 15), (760, .union 483 456),
  (13, .union 483 468), (775, .union 484 387), (773, .union 485 402), (408, .union 486 424), (366, .union 486 476),
  (463, .union 488 389), (773, .union 489 15), (773, .union 490 15), (344, .union 492 466), (430, .union 492 482),
  (3099, .union 496 15), (132, .union 497 39), (1187, .union 497 118), (1505, .union 498 15), (314, .union 498 43),
  (408, .union 500 78), (1240, .union 500 122), (652, .union 504 15), (1167, .union 504 117), (795, .union 3585 116),
  (846, .union 3585 418), (372, .union 3585 436), (2013, .union 3586 15), (867, .union 3587 482), (586, .union 3588 15),
  (510, .union 3588 396), (442, .union 3588 434), (476, .union 3588 465), (685, .union 3589 113), (182, .union 3589 440),
  (458, .union 3590 116), (233, .union 3590 456), (175, .union 3590 468), (445, .union 3592 15), (1569, .union 3592 402),
  (174, .union 3593 113), (692, .union 3593 452), (521, .union 3594 452), (345, .union 3594 484), (867, .union 3596 120),
  (2180, .union 3600 15), (557, .union 3600 43), (1120, .union 3601 472), (631, .union 3601 480), (1630, .union 3602 420),
  (122, .union 3602 465), (227, .union 3603 466), (1252, .union 3604 404), (500, .union 3604 497), (227, .union 3605 468),
  (227, .union 3606 114), (1751, .union 3608 15), (227, .union 3609 15), (227, .union 3610 15), (56, .union 3612 15),
  (170, .union 3612 500), (2737, .union 3616 15), (1704, .union 3617 15), (48, .union 3617 482), (496, .union 3618 387),
  (201, .union 3618 432), (579, .union 3618 449), (475, .union 3618 468), (227, .union 3619 417), (335, .union 3620 433),
  (1416, .union 3620 449), (227, .union 3621 404), (227, .union 3622 480), (285, .union 3624 113), (125, .union 3624 387),
  (1342, .union 3624 418), (227, .union 3625 452), (227, .union 3626 424), (227, .union 3628 449), (2636, .union 3632 15),
  (785, .union 3633 15), (283, .union 3633 424), (204, .union 3633 442), (89, .union 3634 15), (1183, .union 3634 433),
  (1272, .union 3636 15), (1272, .union 3640 15), (2689, .union 3648 15), (48, .union 3648 116), (1751, .union 3649 15),
  (627, .union 3650 468), (1124, .union 3650 481), (227, .union 3651 482), (1751, .union 3652 488), (227, .union 3653 116),
  (227, .union 3654 482), (312, .union 3656 466), (346, .union 3656 481), (1093, .union 3656 484), (227, .union 3657 120),
  (227, .union 3658 120), (227, .union 3660 444), (2636, .union 3664 15), (874, .union 3665 15), (398, .union 3665 434),
  (315, .union 3666 23), (958, .union 3666 401), (1272, .union 3668 15), (1272, .union 3672 15), (1910, .union 3680 15),
  (726, .union 3680 437), (1272, .union 3681 15), (1101, .union 3682 15), (171, .union 3682 114), (1272, .union 3684 15),
  (499, .union 3688 15), (773, .union 3688 474), (2318, .union 3696 15), (575, .union 3697 15), (746, .union 3698 15),
  (623, .union 3700 15), (575, .union 3704 15), (2608, .union 3968 15), (117, .union 3968 113), (1377, .union 3969 15),
  (1377, .union 3970 15), (1240, .union 3972 124), (137, .union 3972 470), (539, .union 3976 15), (773, .union 3976 469),
  (65, .union 3976 480), (2423, .union 3984 15), (697, .union 3985 15), (697, .union 3986 15), (1948, .union 3988 15),
  (697, .union 3992 15), (2423, .union 4000 15), (697, .union 4001 15), (697, .union 4002 15), (697, .union 4004 15),
  (697, .union 4008 15), (169, .union 4016 113), (151, .union 4016 120), (201, .union 4016 408), (201, .union 4016 433),
  (773, .union 4016 438), (408, .union 4016 476), (2423, .union 4032 15), (697, .union 4033 15), (697, .union 4034 15),
  (697, .union 4036 15), (697, .union 4040 15), (103, .union 4048 23), (8, .union 4048 30), (173, .union 4048 116),
  (73, .union 4048 117), (201, .union 4048 404), (201, .union 4048 408), (1144, .union 4048 436), (1317, .union 4064 114),
  (136, .union 4064 424), (48, .union 4064 437), (201, .union 4064 450), (201, .union 4064 452), (849, .union 4080 120),
  (318, .union 4080 440), (1169, .fixed 7 false), (1169, .fixed 11 false), (1169, .fixed 13 false), (1169, .fixed 14 false),
  (95381, .fixed 15 true), (1732, .fixed 19 false), (1732, .fixed 21 false), (1732, .fixed 22 false), (1732, .fixed 25 false),
  (1732, .fixed 26 false), (1732, .fixed 28 false), (1732, .fixed 35 false), (1732, .fixed 37 false), (1732, .fixed 38 false),
  (1732, .fixed 41 false), (1732, .fixed 42 false), (1732, .fixed 44 false), (2295, .fixed 49 false), (2295, .fixed 50 false),
  (1595, .fixed 51 false), (2295, .fixed 52 false), (1595, .fixed 53 false), (1595, .fixed 54 false), (2295, .fixed 56 false),
  (1595, .fixed 57 false), (1595, .fixed 58 false), (1595, .fixed 60 false), (1732, .fixed 67 false), (1732, .fixed 69 false),
  (1732, .fixed 70 false), (1732, .fixed 73 false), (1732, .fixed 74 false), (1732, .fixed 76 false), (2295, .fixed 81 false),
  (2295, .fixed 82 false), (1595, .fixed 83 false), (2295, .fixed 84 false), (1595, .fixed 85 false), (1595, .fixed 86 false),
  (2295, .fixed 88 false), (1595, .fixed 89 false), (1595, .fixed 90 false), (1595, .fixed 92 false), (2295, .fixed 97 false),
  (2295, .fixed 98 false), (1595, .fixed 99 false), (2295, .fixed 100 false), (1595, .fixed 101 false), (1595, .fixed 102 false),
  (2295, .fixed 104 false), (1595, .fixed 105 false), (1595, .fixed 106 false), (1595, .fixed 108 false), (2858, .fixed 112 false),
  (2352, .fixed 385 false), (2352, .fixed 386 false), (2352, .fixed 388 false), (2352, .fixed 392 false), (2915, .fixed 400 false),
  (1329, .fixed 403 false), (1329, .fixed 405 false), (1329, .fixed 406 false), (1329, .fixed 409 false), (1329, .fixed 410 false),
  (1329, .fixed 412 false), (2915, .fixed 416 false), (1329, .fixed 419 false), (1329, .fixed 421 false), (1329, .fixed 422 false),
  (1329, .fixed 425 false), (1329, .fixed 426 false), (1329, .fixed 428 false), (2915, .fixed 448 false), (1329, .fixed 451 false),
  (1329, .fixed 453 false), (1329, .fixed 454 false), (1329, .fixed 457 false), (1329, .fixed 458 false), (1329, .fixed 460 false),
  (2620, .fixed 3584 false), (9750, .known 4031), (9750, .known 4063), (9750, .known 4079), (7900, .known 4087),
  (7900, .known 4091), (7900, .known 4093), (7900, .known 4094), (12000, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode11 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix11 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows11 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix11
    cardinalityTwelveSevenTiedPairTripleRows11 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode11
end UnionClosedBoundary.FiniteMask
