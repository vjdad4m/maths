import CardinalityTwelveEightSinglePeripheralTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightSinglePeripheralTripleRows22 : ShapeLPCombo 12 := [
  (24, .score 0), (5, .score 1), (5, .score 2), (5, .score 3), (5, .score 4),
  (5, .score 5), (5, .score 6), (35, .score 8), (12, .score 9), (14, .union 78 54),
  (28, .union 78 60), (19, .union 86 46), (22, .union 102 78), (9, .union 120 90), (154, .union 385 15),
  (154, .union 385 23), (154, .union 385 27), (154, .union 385 29), (327, .union 385 30), (52, .union 385 31),
  (154, .union 385 39), (154, .union 385 43), (154, .union 385 45), (254, .union 385 46), (124, .union 385 47),
  (154, .union 385 51), (154, .union 385 53), (254, .union 385 54), (124, .union 385 55), (154, .union 385 57),
  (327, .union 385 58), (52, .union 385 59), (290, .union 385 60), (88, .union 385 61), (336, .union 385 62),
  (75, .union 385 63), (154, .union 385 71), (154, .union 385 75), (154, .union 385 77), (254, .union 385 78),
  (124, .union 385 79), (154, .union 385 83), (154, .union 385 85), (254, .union 385 86), (124, .union 385 87),
  (154, .union 385 89), (313, .union 385 90), (66, .union 385 91), (327, .union 385 92), (52, .union 385 93),
  (336, .union 385 94), (75, .union 385 95), (154, .union 385 99), (154, .union 385 101), (254, .union 385 102),
  (124, .union 385 103), (154, .union 385 105), (312, .union 385 106), (67, .union 385 107), (327, .union 385 108),
  (52, .union 385 109), (358, .union 385 110), (75, .union 385 111), (154, .union 385 113), (291, .union 385 114),
  (87, .union 385 115), (318, .union 385 116), (61, .union 385 117), (336, .union 385 118), (75, .union 385 119),
  (254, .union 385 120), (124, .union 385 121), (345, .union 385 122), (75, .union 385 123), (336, .union 385 124),
  (75, .union 385 125), (387, .union 385 126), (52, .union 385 270), (52, .union 385 278), (52, .union 385 282),
  (52, .union 385 284), (52, .union 385 294), (52, .union 385 298), (52, .union 385 300), (52, .union 385 306),
  (52, .union 385 308), (52, .union 385 312), (52, .union 385 326), (52, .union 385 330), (52, .union 385 332),
  (52, .union 385 338), (52, .union 385 340), (52, .union 385 344), (52, .union 385 354), (52, .union 385 356),
  (52, .union 385 360), (52, .union 385 368), (9, .union 392 46), (64, .union 392 117), (14, .union 394 54),
  (9, .union 394 78), (73, .union 394 109), (11, .union 396 107), (53, .union 398 385), (9, .union 400 60),
  (28, .union 400 107), (44, .union 404 46), (53, .union 406 385), (53, .union 410 385), (53, .union 412 385),
  (9, .union 416 54), (53, .union 422 385), (53, .union 426 385), (53, .union 428 385), (14, .union 432 106),
  (53, .union 434 385), (53, .union 436 385), (53, .union 440 385), (20, .union 450 31), (53, .union 454 385),
  (44, .union 456 86), (53, .union 458 385), (53, .union 460 385), (69, .union 464 59), (9, .union 464 86),
  (53, .union 466 385), (53, .union 468 385), (53, .union 472 385), (96, .union 480 385), (53, .union 484 385),
  (53, .union 488 385), (36, .union 3584 31), (36, .union 3584 61), (51, .union 3584 404), (51, .union 3584 418),
  (38, .union 3584 448), (51, .union 3584 456), (53, .union 3584 482), (36, .union 3585 102), (1, .union 3585 106),
  (257, .union 3586 385), (93, .union 3586 420), (36, .union 3587 54), (39, .union 3587 120), (58, .union 3587 385),
  (2, .union 3587 420), (350, .union 3588 385), (153, .union 3589 385), (364, .union 3590 385), (109, .union 3591 385),
  (36, .union 3592 93), (141, .union 3592 385), (44, .union 3592 418), (50, .union 3592 496), (153, .union 3593 385),
  (364, .union 3594 385), (109, .union 3595 385), (364, .union 3596 385), (109, .union 3597 385), (359, .union 3598 385),
  (46, .union 3599 385), (18, .union 3600 107), (178, .union 3600 385), (51, .union 3600 402), (51, .union 3600 408),
  (51, .union 3600 448), (153, .union 3601 385), (364, .union 3602 385), (109, .union 3603 385), (364, .union 3604 385),
  (109, .union 3605 385), (359, .union 3606 385), (46, .union 3607 385), (364, .union 3608 385), (109, .union 3609 385),
  (359, .union 3610 385), (46, .union 3611 385), (359, .union 3612 385), (46, .union 3613 385), (335, .union 3614 385),
  (340, .union 3616 385), (11, .union 3616 432), (51, .union 3617 91), (9, .union 3617 116), (48, .union 3617 396),
  (44, .union 3617 408), (364, .union 3618 385), (109, .union 3619 385), (364, .union 3620 385), (109, .union 3621 385),
  (359, .union 3622 385), (46, .union 3623 385), (364, .union 3624 385), (109, .union 3625 385), (359, .union 3626 385),
  (359, .union 3628 385), (46, .union 3629 385), (335, .union 3630 385), (364, .union 3632 385), (109, .union 3633 385),
  (359, .union 3634 385), (46, .union 3635 392), (359, .union 3636 385), (46, .union 3637 385), (335, .union 3638 385),
  (359, .union 3640 385), (46, .union 3641 416), (335, .union 3642 385), (335, .union 3644 385), (1, .union 3646 115),
  (75, .union 3646 386), (119, .union 3646 388), (12, .union 3646 416), (66, .union 3646 432), (17, .union 3646 3587),
  (36, .union 3648 114), (36, .union 3648 115), (51, .union 3648 416), (96, .union 3648 424), (29, .union 3648 448),
  (51, .union 3648 450), (51, .union 3648 452), (153, .union 3649 385), (364, .union 3650 385), (109, .union 3651 385),
  (364, .union 3652 385), (109, .union 3653 385), (359, .union 3654 385), (4, .union 3655 59), (36, .union 3655 3592),
  (364, .union 3656 385), (109, .union 3657 385), (359, .union 3658 385), (17, .union 3659 31), (359, .union 3660 385),
  (46, .union 3661 385), (335, .union 3662 385), (364, .union 3664 385), (109, .union 3665 385), (359, .union 3666 385),
  (7, .union 3667 91), (15, .union 3667 102), (24, .union 3667 450), (359, .union 3668 385), (46, .union 3669 385),
  (335, .union 3670 385), (359, .union 3672 385), (335, .union 3674 385), (335, .union 3676 385), (44, .union 3678 386),
  (82, .union 3678 400), (44, .union 3678 402), (121, .union 3678 3585), (364, .union 3680 385), (109, .union 3681 385),
  (359, .union 3682 385), (5, .union 3683 90), (24, .union 3683 120), (17, .union 3683 464), (359, .union 3684 385),
  (46, .union 3685 3627), (335, .union 3686 385), (359, .union 3688 385), (46, .union 3689 385), (335, .union 3690 385),
  (335, .union 3692 385), (359, .union 3696 385), (370, .union 3698 385), (335, .union 3700 385), (335, .union 3704 385),
  (76, .union 3840 385), (20, .union 3842 3585), (28, .union 3844 3592), (28, .union 3848 385), (28, .union 3856 385),
  (28, .union 3872 390), (28, .union 3904 385), (42, .union 3968 390), (36, .union 3968 396), (3, .union 3968 496),
  (25, .union 3970 385), (16, .union 3972 3592), (9, .union 3972 3842), (37, .union 3973 93), (5, .union 3973 432),
  (30, .union 3973 3659), (46, .union 3973 3673), (46, .union 3973 3697), (25, .union 3976 385), (7, .union 3977 3655),
  (25, .union 3984 385), (44, .union 3985 452), (25, .union 4000 390), (92, .union 4032 385), (165, .fixed 7 false),
  (165, .fixed 11 false), (165, .fixed 13 false), (299, .fixed 14 false), (165, .fixed 19 false), (165, .fixed 21 false),
  (299, .fixed 22 false), (165, .fixed 25 false), (299, .fixed 26 false), (299, .fixed 28 false), (165, .fixed 35 false),
  (165, .fixed 37 false), (299, .fixed 38 false), (165, .fixed 41 false), (299, .fixed 42 false), (299, .fixed 44 false),
  (165, .fixed 49 false), (299, .fixed 50 false), (299, .fixed 52 false), (299, .fixed 56 false), (165, .fixed 67 false),
  (165, .fixed 69 false), (299, .fixed 70 false), (165, .fixed 73 false), (299, .fixed 74 false), (299, .fixed 76 false),
  (165, .fixed 81 false), (299, .fixed 82 false), (299, .fixed 84 false), (299, .fixed 88 false), (165, .fixed 97 false),
  (299, .fixed 98 false), (299, .fixed 100 false), (299, .fixed 104 false), (299, .fixed 112 false), (85, .fixed 262 false),
  (85, .fixed 266 false), (85, .fixed 268 false), (85, .fixed 274 false), (85, .fixed 276 false), (85, .fixed 280 false),
  (85, .fixed 290 false), (85, .fixed 292 false), (85, .fixed 296 false), (85, .fixed 304 false), (85, .fixed 322 false),
  (85, .fixed 324 false), (85, .fixed 328 false), (85, .fixed 336 false), (85, .fixed 352 false), (35821, .fixed 385 true),
  (1100, .known 3967), (990, .known 4031), (990, .known 4063), (990, .known 4079), (990, .known 4087),
  (990, .known 4091), (990, .known 4093), (547, .known 4094), (1200, .known 4095)]

def cardinalityTwelveEightSinglePeripheralTripleNode22 : ShapeUnsat 12 cardinalityTwelveEightSinglePeripheralTripleShape cardinalityTwelveEightSinglePeripheralTripleFix22 :=
  .leaf cardinalityTwelveEightSinglePeripheralTripleRows22 (lpPass_from_twelveFast cardinalityTwelveEightSinglePeripheralTripleShape (shapeKnown 12 cardinalityTwelveEightSinglePeripheralTripleShape) cardinalityTwelveEightSinglePeripheralTripleFix22
    cardinalityTwelveEightSinglePeripheralTripleRows22 cardinalityTwelveEightSinglePeripheralTripleSlots cardinalityTwelveEightSinglePeripheralTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveEightSinglePeripheralTripleNode22
end UnionClosedBoundary.FiniteMask
