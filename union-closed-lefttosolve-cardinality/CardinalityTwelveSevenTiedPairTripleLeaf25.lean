import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows25 : ShapeLPCombo 12 := [
  (14, .score 0), (16, .score 1), (16, .score 2), (4, .score 3), (4, .score 4),
  (4, .score 5), (4, .score 6), (12, .score 7), (24, .score 9), (7, .union 27 7),
  (7, .union 39 23), (7, .union 46 7), (122, .union 61 7), (102, .union 62 7), (7, .union 78 7),
  (7, .union 83 7), (74, .union 91 7), (74, .union 107 7), (74, .union 113 7), (158, .union 121 7),
  (41, .union 387 7), (115, .union 394 7), (115, .union 402 7), (206, .union 412 7), (115, .union 417 7),
  (111, .union 425 7), (95, .union 428 7), (206, .union 433 7), (148, .union 440 7), (166, .union 444 7),
  (115, .union 452 7), (206, .union 456 7), (206, .union 464 7), (148, .union 474 7), (166, .union 476 7),
  (206, .union 480 7), (162, .union 489 7), (152, .union 490 7), (314, .union 496 7), (58, .union 504 7),
  (49, .union 504 91), (102, .union 504 110), (145, .union 505 7), (118, .union 506 7), (118, .union 508 7),
  (6611, .union 3584 7), (43, .union 3584 15), (142, .union 3584 27), (148, .union 3584 29), (132, .union 3584 30),
  (37, .union 3584 39), (148, .union 3584 43), (148, .union 3584 45), (126, .union 3584 46), (148, .union 3584 51),
  (148, .union 3584 53), (132, .union 3584 54), (254, .union 3584 57), (214, .union 3584 58), (237, .union 3584 60),
  (43, .union 3584 71), (148, .union 3584 75), (148, .union 3584 77), (126, .union 3584 78), (142, .union 3584 83),
  (148, .union 3584 85), (132, .union 3584 86), (254, .union 3584 89), (237, .union 3584 90), (237, .union 3584 92),
  (122, .union 3584 93), (102, .union 3584 94), (148, .union 3584 99), (148, .union 3584 101), (132, .union 3584 102),
  (254, .union 3584 105), (237, .union 3584 106), (237, .union 3584 108), (180, .union 3584 113), (237, .union 3584 114),
  (197, .union 3584 387), (120, .union 3584 389), (104, .union 3584 390), (21, .union 3584 393), (48, .union 3584 394),
  (87, .union 3584 395), (55, .union 3584 396), (67, .union 3584 398), (21, .union 3584 401), (48, .union 3584 402),
  (87, .union 3584 403), (209, .union 3584 404), (136, .union 3584 410), (21, .union 3584 417), (48, .union 3584 418),
  (87, .union 3584 419), (48, .union 3584 420), (87, .union 3584 421), (105, .union 3584 425), (102, .union 3584 428),
  (189, .union 3584 441), (166, .union 3584 442), (150, .union 3584 449), (48, .union 3584 450), (48, .union 3584 452),
  (196, .union 3584 468), (14, .union 3584 470), (189, .union 3584 473), (166, .union 3584 492), (189, .union 3584 497),
  (166, .union 3584 498), (166, .union 3584 500), (109, .union 3584 504), (23, .union 3585 58), (130, .union 3585 488),
  (75, .union 3586 440), (63, .union 3586 472), (77, .union 3588 472), (61, .union 3588 488), (237, .union 3591 116),
  (343, .union 3591 120), (204, .union 3591 393), (46, .union 3591 394), (154, .union 3591 396), (87, .union 3591 397),
  (204, .union 3591 401), (46, .union 3591 402), (87, .union 3591 405), (67, .union 3591 406), (314, .union 3591 408),
  (216, .union 3591 409), (60, .union 3591 410), (89, .union 3591 417), (160, .union 3591 418), (160, .union 3591 420),
  (67, .union 3591 422), (314, .union 3591 424), (196, .union 3591 426), (314, .union 3591 432), (10, .union 3591 433),
  (196, .union 3591 434), (196, .union 3591 436), (75, .union 3591 449), (160, .union 3591 450), (87, .union 3591 451),
  (46, .union 3591 452), (87, .union 3591 453), (67, .union 3591 454), (109, .union 3591 456), (216, .union 3591 457),
  (196, .union 3591 458), (196, .union 3591 460), (109, .union 3591 464), (216, .union 3591 465), (196, .union 3591 466),
  (109, .union 3591 480), (216, .union 3591 481), (196, .union 3591 482), (196, .union 3591 484), (243, .union 3592 7),
  (17, .union 3593 440), (11, .union 3593 496), (37, .union 3593 3591), (58, .union 3594 488), (2, .union 3596 7),
  (243, .union 3600 7), (82, .union 3601 7), (1, .union 3601 3596), (7, .union 3602 3593), (44, .union 3602 3596),
  (85, .union 3604 440), (237, .union 3608 7), (86, .union 3609 7), (63, .union 3610 7), (63, .union 3612 7),
  (243, .union 3616 7), (53, .union 3617 472), (76, .union 3617 488), (34, .union 3618 7), (75, .union 3618 472),
  (12, .union 3620 7), (1, .union 3620 3593), (51, .union 3620 3594), (1, .union 3620 3601), (44, .union 3620 3602),
  (237, .union 3624 7), (86, .union 3625 7), (63, .union 3626 7), (63, .union 3628 7), (237, .union 3632 7),
  (86, .union 3633 7), (63, .union 3634 7), (63, .union 3636 7), (215, .union 3640 7), (158, .union 3641 7),
  (122, .union 3641 59), (96, .union 3642 118), (50, .union 3642 121), (67, .union 3642 124), (218, .union 3644 7),
  (18, .union 3644 3593), (44, .union 3648 7), (82, .union 3648 122), (34, .union 3648 123), (82, .union 3648 124),
  (129, .union 3649 7), (58, .union 3650 472), (51, .union 3650 3596), (109, .union 3652 3591), (237, .union 3656 7),
  (86, .union 3657 7), (63, .union 3658 7), (63, .union 3660 7), (237, .union 3664 7), (86, .union 3665 7),
  (63, .union 3666 7), (63, .union 3668 7), (215, .union 3672 7), (139, .union 3673 7), (79, .union 3673 125),
  (25, .union 3673 411), (37, .union 3673 461), (46, .union 3674 7), (49, .union 3674 107), (6, .union 3674 118),
  (44, .union 3674 123), (55, .union 3674 126), (37, .union 3674 459), (191, .union 3676 7), (45, .union 3676 3601),
  (237, .union 3680 7), (86, .union 3681 7), (63, .union 3682 7), (63, .union 3684 7), (215, .union 3688 7),
  (248, .union 3689 7), (32, .union 3689 109), (25, .union 3690 7), (82, .union 3690 117), (37, .union 3690 427),
  (14, .union 3690 462), (37, .union 3690 483), (14, .union 3690 486), (28, .union 3690 489), (103, .union 3692 7),
  (58, .union 3692 122), (37, .union 3692 429), (37, .union 3692 485), (117, .union 3696 7), (59, .union 3696 115),
  (25, .union 3696 117), (14, .union 3696 438), (151, .union 3697 63), (30, .union 3697 121), (4, .union 3697 124),
  (21, .union 3697 3593), (236, .union 3698 7), (175, .union 3704 7), (203, .union 3968 7), (45, .union 3969 7),
  (21, .union 3970 7), (21, .union 3972 7), (160, .union 3976 7), (13, .union 3976 121), (7, .union 3980 469),
  (174, .union 3984 7), (73, .union 3988 7), (77, .union 3988 124), (10, .union 3988 467), (127, .union 3992 7),
  (174, .union 4000 7), (127, .union 4008 7), (100, .union 4016 7), (15, .union 4016 117), (12, .union 4016 469),
  (12, .union 4024 411), (14, .union 4024 414), (37, .union 4024 435), (128, .union 4032 7), (27, .union 4032 109),
  (19, .union 4032 469), (37, .union 4033 23), (37, .union 4033 413), (37, .union 4033 437), (18, .union 4033 474),
  (100, .union 4040 7), (14, .union 4040 430), (14, .union 4040 490), (127, .union 4048 7), (60, .union 4052 7),
  (17, .union 4056 3593), (10, .union 4056 3596), (13, .union 4056 3602), (24, .union 4056 3604), (100, .union 4064 7),
  (27, .union 4064 467), (63, .union 4072 109), (63, .union 4080 115), (91, .union 4088 122), (18361, .fixed 7 true),
  (157, .fixed 11 false), (157, .fixed 13 false), (144, .fixed 14 false), (157, .fixed 19 false), (157, .fixed 21 false),
  (144, .fixed 22 false), (239, .fixed 25 false), (226, .fixed 26 false), (226, .fixed 28 false), (157, .fixed 35 false),
  (157, .fixed 37 false), (144, .fixed 38 false), (239, .fixed 41 false), (226, .fixed 42 false), (226, .fixed 44 false),
  (239, .fixed 49 false), (226, .fixed 50 false), (226, .fixed 52 false), (308, .fixed 56 false), (157, .fixed 67 false),
  (157, .fixed 69 false), (144, .fixed 70 false), (239, .fixed 73 false), (226, .fixed 74 false), (226, .fixed 76 false),
  (239, .fixed 81 false), (226, .fixed 82 false), (226, .fixed 84 false), (308, .fixed 88 false), (239, .fixed 97 false),
  (226, .fixed 98 false), (226, .fixed 100 false), (308, .fixed 104 false), (308, .fixed 112 false), (217, .fixed 385 false),
  (204, .fixed 386 false), (204, .fixed 388 false), (286, .fixed 392 false), (286, .fixed 400 false), (286, .fixed 416 false),
  (286, .fixed 448 false), (15354, .fixed 3584 true), (1000, .known 4031), (1000, .known 4063), (1000, .known 4079),
  (1000, .known 4087), (730, .known 4091), (730, .known 4093), (772, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode25 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix25 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows25 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix25
    cardinalityTwelveSevenTiedPairTripleRows25 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode25
end UnionClosedBoundary.FiniteMask
