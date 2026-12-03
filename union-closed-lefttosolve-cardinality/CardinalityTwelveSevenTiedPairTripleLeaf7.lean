import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows7 : ShapeLPCombo 12 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (6, .score 4),
  (6, .score 5), (6, .score 6), (16, .score 7), (26, .score 9), (1, .union 79 61),
  (68, .union 93 55), (61, .union 387 55), (69, .union 389 93), (60, .union 390 110), (69, .union 393 107),
  (59, .union 393 109), (112, .union 394 390), (57, .union 396 121), (87, .union 399 31), (71, .union 399 59),
  (109, .union 399 61), (125, .union 399 87), (137, .union 399 103), (64, .union 399 109), (157, .union 399 117),
  (106, .union 399 122), (8, .union 402 55), (52, .union 402 399), (3, .union 404 109), (92, .union 404 389),
  (49, .union 408 91), (75, .union 408 401), (2, .union 414 122), (14, .union 417 59), (138, .union 418 399),
  (33, .union 420 417), (54, .union 424 396), (44, .union 424 418), (20, .union 427 122), (167, .union 432 417),
  (55, .union 435 424), (80, .union 438 399), (7, .union 441 61), (11, .union 441 117), (62, .union 441 396),
  (69, .union 442 404), (84, .union 449 118), (111, .union 449 387), (138, .union 450 399), (12, .union 452 87),
  (20, .union 452 407), (25, .union 452 435), (20, .union 455 402), (44, .union 456 393), (60, .union 456 394),
  (10, .union 456 429), (20, .union 459 408), (20, .union 461 61), (11, .union 462 442), (134, .union 464 399),
  (121, .union 464 401), (17, .union 470 401), (11, .union 476 109), (69, .union 476 402), (58, .union 480 399),
  (88, .union 480 432), (100, .union 480 456), (9, .union 480 462), (29, .union 483 123), (50, .union 483 404),
  (6, .union 485 418), (45, .union 485 450), (23, .union 485 470), (61, .union 486 122), (19, .union 486 449),
  (80, .union 497 492), (132, .union 498 121), (108, .union 500 94), (140, .union 504 399), (172, .union 3585 399),
  (107, .union 3586 399), (65, .union 3586 402), (87, .union 3587 399), (103, .union 3588 124), (69, .union 3588 452),
  (87, .union 3589 115), (87, .union 3590 91), (68, .union 3592 107), (26, .union 3592 118), (69, .union 3592 408),
  (1, .union 3592 424), (8, .union 3592 498), (87, .union 3593 399), (87, .union 3594 399), (38, .union 3596 62),
  (2, .union 3596 115), (21, .union 3596 399), (26, .union 3596 418), (214, .union 3600 399), (16, .union 3601 62),
  (121, .union 3601 399), (137, .union 3602 399), (20, .union 3603 399), (137, .union 3604 399), (20, .union 3605 399),
  (20, .union 3606 399), (20, .union 3608 411), (77, .union 3608 452), (40, .union 3608 470), (20, .union 3609 110),
  (20, .union 3610 117), (7, .union 3612 47), (13, .union 3612 399), (214, .union 3616 399), (137, .union 3617 399),
  (137, .union 3618 399), (3, .union 3620 62), (134, .union 3620 399), (20, .union 3621 399), (20, .union 3622 399),
  (86, .union 3624 79), (30, .union 3624 94), (11, .union 3624 389), (10, .union 3624 429), (1, .union 3624 483),
  (13, .union 3625 59), (7, .union 3625 124), (20, .union 3626 399), (20, .union 3628 115), (181, .union 3632 420),
  (7, .union 3632 485), (31, .union 3633 450), (11, .union 3634 452), (20, .union 3634 3619), (49, .union 3634 3633),
  (80, .union 3636 47), (80, .union 3640 62), (214, .union 3648 399), (137, .union 3649 399), (137, .union 3650 399),
  (20, .union 3651 399), (137, .union 3652 399), (20, .union 3653 399), (20, .union 3654 399), (23, .union 3656 59),
  (78, .union 3656 124), (37, .union 3656 497), (20, .union 3657 399), (2, .union 3658 91), (18, .union 3658 414),
  (20, .union 3660 490), (80, .union 3664 119), (28, .union 3664 125), (80, .union 3664 444), (80, .union 3665 437),
  (80, .union 3666 473), (18, .union 3668 59), (51, .union 3668 123), (12, .union 3668 125), (57, .union 3672 110),
  (3, .union 3672 118), (20, .union 3672 413), (76, .union 3680 118), (80, .union 3680 126), (32, .union 3680 500),
  (80, .union 3681 115), (20, .union 3682 95), (20, .union 3682 111), (40, .union 3682 125), (20, .union 3684 63),
  (20, .union 3684 430), (40, .union 3684 490), (80, .union 3688 474), (60, .union 3696 424), (80, .union 3696 489),
  (77, .union 3968 467), (60, .union 3968 469), (20, .union 3969 490), (17, .union 3970 399), (3, .union 3970 467),
  (20, .union 3972 423), (20, .union 3976 469), (80, .union 3984 399), (80, .union 4000 399), (57, .union 4032 399),
  (23, .union 4032 497), (185, .fixed 7 false), (185, .fixed 11 false), (185, .fixed 13 false), (185, .fixed 14 false),
  (131, .fixed 15 false), (217, .fixed 19 false), (217, .fixed 21 false), (217, .fixed 22 false), (172, .fixed 23 false),
  (217, .fixed 25 false), (217, .fixed 26 false), (172, .fixed 27 false), (217, .fixed 28 false), (172, .fixed 29 false),
  (172, .fixed 30 false), (217, .fixed 35 false), (217, .fixed 37 false), (217, .fixed 38 false), (172, .fixed 39 false),
  (217, .fixed 41 false), (217, .fixed 42 false), (172, .fixed 43 false), (217, .fixed 44 false), (172, .fixed 45 false),
  (172, .fixed 46 false), (249, .fixed 49 false), (249, .fixed 50 false), (214, .fixed 51 false), (249, .fixed 52 false),
  (214, .fixed 53 false), (214, .fixed 54 false), (249, .fixed 56 false), (214, .fixed 57 false), (214, .fixed 58 false),
  (214, .fixed 60 false), (217, .fixed 67 false), (217, .fixed 69 false), (217, .fixed 70 false), (172, .fixed 71 false),
  (217, .fixed 73 false), (217, .fixed 74 false), (172, .fixed 75 false), (217, .fixed 76 false), (172, .fixed 77 false),
  (172, .fixed 78 false), (249, .fixed 81 false), (249, .fixed 82 false), (214, .fixed 83 false), (249, .fixed 84 false),
  (214, .fixed 85 false), (214, .fixed 86 false), (249, .fixed 88 false), (214, .fixed 89 false), (214, .fixed 90 false),
  (214, .fixed 92 false), (249, .fixed 97 false), (249, .fixed 98 false), (214, .fixed 99 false), (249, .fixed 100 false),
  (214, .fixed 101 false), (214, .fixed 102 false), (249, .fixed 104 false), (214, .fixed 105 false), (214, .fixed 106 false),
  (214, .fixed 108 false), (282, .fixed 112 false), (255, .fixed 113 false), (255, .fixed 114 false), (255, .fixed 116 false),
  (255, .fixed 120 false), (217, .fixed 385 false), (217, .fixed 386 false), (217, .fixed 388 false), (87, .fixed 391 false),
  (217, .fixed 392 false), (87, .fixed 395 false), (87, .fixed 397 false), (199, .fixed 398 false), (4505, .fixed 399 true),
  (249, .fixed 400 false), (137, .fixed 403 false), (229, .fixed 405 false), (137, .fixed 406 false), (213, .fixed 409 false),
  (137, .fixed 410 false), (137, .fixed 412 false), (249, .fixed 416 false), (137, .fixed 419 false), (170, .fixed 421 false),
  (137, .fixed 422 false), (137, .fixed 425 false), (181, .fixed 426 false), (191, .fixed 428 false), (355, .fixed 433 false),
  (188, .fixed 434 false), (188, .fixed 436 false), (188, .fixed 440 false), (249, .fixed 448 false), (248, .fixed 451 false),
  (137, .fixed 453 false), (137, .fixed 454 false), (181, .fixed 457 false), (197, .fixed 458 false), (137, .fixed 460 false),
  (309, .fixed 465 false), (188, .fixed 466 false), (188, .fixed 468 false), (188, .fixed 472 false), (188, .fixed 481 false),
  (188, .fixed 482 false), (188, .fixed 484 false), (289, .fixed 488 false), (327, .fixed 496 false), (217, .fixed 3584 false),
  (970, .known 4031), (970, .known 4063), (970, .known 4079), (864, .known 4087), (864, .known 4091),
  (864, .known 4093), (864, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode7 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix7 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows7 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix7
    cardinalityTwelveSevenTiedPairTripleRows7 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode7
end UnionClosedBoundary.FiniteMask
