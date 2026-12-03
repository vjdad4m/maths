import CardinalityTwelveSevenTwoPairsPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTwoPairsPeripheralRows12 : ShapeLPCombo 12 := [
  (12, .score 0), (12, .score 1), (13, .score 2), (4, .score 3), (4, .score 4),
  (4, .score 5), (4, .score 6), (18, .score 7), (29, .score 11), (52, .union 394 124),
  (33, .union 395 61), (55, .union 395 118), (87, .union 398 125), (18, .union 401 61), (18, .union 401 93),
  (108, .union 401 118), (11, .union 401 124), (10, .union 409 94), (10, .union 409 119), (53, .union 409 122),
  (47, .union 409 406), (11, .union 410 61), (42, .union 414 124), (13, .union 417 107), (41, .union 420 419),
  (87, .union 421 122), (18, .union 425 109), (103, .union 425 110), (44, .union 427 397), (61, .union 434 425),
  (18, .union 436 118), (75, .union 452 403), (87, .union 453 434), (69, .union 454 451), (6, .union 456 430),
  (10, .union 459 121), (4, .union 459 417), (30, .union 459 429), (26, .union 460 107), (44, .union 460 435),
  (3, .union 461 430), (42, .union 462 121), (83, .union 465 61), (39, .union 465 406), (18, .union 465 454),
  (16, .union 467 409), (24, .union 469 107), (18, .union 469 436), (14, .union 470 467), (43, .union 482 397),
  (15, .union 482 433), (29, .union 483 59), (2, .union 483 434), (35, .union 484 107), (4, .union 484 394),
  (42, .union 486 485), (100, .union 2055 31), (103, .union 2055 47), (103, .union 2055 55), (144, .union 2055 59),
  (194, .union 2055 62), (38, .union 2055 63), (100, .union 2055 79), (103, .union 2055 87), (195, .union 2055 91),
  (123, .union 2055 94), (58, .union 2055 95), (100, .union 2055 103), (176, .union 2055 109), (43, .union 2055 110),
  (58, .union 2055 111), (117, .union 2055 115), (194, .union 2055 117), (48, .union 2055 119), (183, .union 2055 121),
  (160, .union 2055 123), (157, .union 2055 126), (116, .union 2055 387), (115, .union 2055 389), (115, .union 2055 390),
  (193, .union 2055 393), (137, .union 2055 394), (192, .union 2055 396), (38, .union 2055 401), (193, .union 2055 402),
  (13, .union 2055 403), (192, .union 2055 404), (87, .union 2055 405), (270, .union 2055 408), (171, .union 2055 410),
  (44, .union 2055 411), (181, .union 2055 412), (193, .union 2055 418), (47, .union 2055 419), (151, .union 2055 420),
  (87, .union 2055 422), (270, .union 2055 424), (182, .union 2055 426), (181, .union 2055 428), (33, .union 2055 430),
  (270, .union 2055 432), (167, .union 2055 433), (144, .union 2055 436), (42, .union 2055 437), (42, .union 2055 438),
  (276, .union 2055 440), (155, .union 2055 441), (155, .union 2055 442), (44, .union 2055 443), (153, .union 2055 444),
  (193, .union 2055 449), (193, .union 2055 450), (19, .union 2055 451), (117, .union 2055 452), (264, .union 2055 456),
  (182, .union 2055 457), (182, .union 2055 458), (38, .union 2055 461), (270, .union 2055 464), (182, .union 2055 466),
  (5, .union 2055 467), (181, .union 2055 468), (28, .union 2055 470), (276, .union 2055 472), (155, .union 2055 473),
  (155, .union 2055 474), (153, .union 2055 476), (218, .union 2055 480), (182, .union 2055 481), (124, .union 2055 482),
  (142, .union 2055 484), (276, .union 2055 488), (155, .union 2055 489), (155, .union 2055 490), (153, .union 2055 492),
  (276, .union 2055 496), (155, .union 2055 497), (155, .union 2055 498), (153, .union 2055 500), (266, .union 2055 504),
  (58, .union 2073 2055), (55, .union 2074 2055), (54, .union 2076 2055), (55, .union 2089 2055), (55, .union 2090 2055),
  (54, .union 2092 2055), (55, .union 2097 2055), (55, .union 2098 2055), (54, .union 2100 2055), (132, .union 2104 93),
  (13, .union 2105 417), (12, .union 2108 126), (58, .union 2121 2055), (55, .union 2122 2055), (54, .union 2124 2055),
  (55, .union 2129 2055), (55, .union 2130 2055), (54, .union 2132 2055), (54, .union 2136 107), (78, .union 2136 115),
  (12, .union 2140 429), (55, .union 2146 124), (54, .union 2148 121), (33, .union 2152 434), (100, .union 2152 2055),
  (10, .union 2153 123), (3, .union 2153 417), (12, .union 2154 118), (1, .union 2154 461), (12, .union 2156 124),
  (111, .union 2160 460), (13, .union 2161 2055), (13, .union 2162 2106), (8, .union 2164 467), (4, .union 2164 2055),
  (31, .union 2168 122), (34, .union 2168 124), (42, .union 2168 413), (45, .union 2440 409), (45, .union 2448 61),
  (45, .union 2464 2055), (61, .union 3585 94), (12, .union 3585 483), (82, .union 3586 417), (45, .union 3586 2496),
  (40, .union 3587 2055), (125, .union 3588 2055), (5, .union 3589 61), (5, .union 3590 124), (203, .union 3592 2055),
  (21, .union 3593 59), (79, .union 3594 417), (21, .union 3594 2160), (44, .union 3596 107), (55, .union 3596 2055),
  (76, .union 3600 124), (52, .union 3600 480), (76, .union 3600 2055), (100, .union 3601 2055), (82, .union 3602 2055),
  (42, .union 3604 465), (13, .union 3604 2137), (13, .union 3604 2138), (31, .union 3604 2145), (194, .union 3608 2055),
  (58, .union 3609 2055), (58, .union 3610 2055), (56, .union 3612 2055), (43, .union 3616 93), (48, .union 3616 110),
  (52, .union 3616 122), (59, .union 3616 2055), (100, .union 3617 2055), (20, .union 3618 63), (1, .union 3618 124),
  (79, .union 3618 3593), (99, .union 3620 2055), (194, .union 3624 2055), (58, .union 3625 2055), (58, .union 3626 2055),
  (56, .union 3628 2055), (194, .union 3632 2055), (58, .union 3633 2055), (58, .union 3634 2055), (56, .union 3636 2055),
  (169, .union 3640 2055), (203, .union 3648 2055), (82, .union 3649 125), (18, .union 3649 3602), (47, .union 3650 2055),
  (53, .union 3650 3585), (66, .union 3652 122), (8, .union 3652 2055), (25, .union 3652 2145), (194, .union 3656 2055),
  (58, .union 3657 2055), (58, .union 3658 2055), (56, .union 3660 2055), (194, .union 3664 2055), (58, .union 3665 2055),
  (58, .union 3666 2055), (56, .union 3668 2055), (169, .union 3672 2055), (194, .union 3680 2055), (58, .union 3681 2055),
  (58, .union 3682 2055), (56, .union 3684 2055), (169, .union 3688 2055), (169, .union 3696 2055), (128, .union 3704 2055),
  (87, .union 3968 2055), (42, .union 3976 2055), (42, .union 3984 2055), (42, .union 4000 2055), (42, .union 4032 2055),
  (137, .fixed 7 false), (198, .fixed 11 false), (197, .fixed 13 false), (197, .fixed 14 false), (126, .fixed 15 false),
  (198, .fixed 19 false), (197, .fixed 21 false), (197, .fixed 22 false), (126, .fixed 23 false), (257, .fixed 25 false),
  (257, .fixed 26 false), (204, .fixed 27 false), (257, .fixed 28 false), (203, .fixed 29 false), (203, .fixed 30 false),
  (198, .fixed 35 false), (197, .fixed 37 false), (197, .fixed 38 false), (126, .fixed 39 false), (257, .fixed 41 false),
  (257, .fixed 42 false), (204, .fixed 43 false), (257, .fixed 44 false), (203, .fixed 45 false), (203, .fixed 46 false),
  (257, .fixed 49 false), (257, .fixed 50 false), (204, .fixed 51 false), (257, .fixed 52 false), (203, .fixed 53 false),
  (203, .fixed 54 false), (317, .fixed 56 false), (281, .fixed 57 false), (281, .fixed 58 false), (280, .fixed 60 false),
  (198, .fixed 67 false), (197, .fixed 69 false), (197, .fixed 70 false), (126, .fixed 71 false), (257, .fixed 73 false),
  (257, .fixed 74 false), (204, .fixed 75 false), (257, .fixed 76 false), (203, .fixed 77 false), (203, .fixed 78 false),
  (257, .fixed 81 false), (257, .fixed 82 false), (204, .fixed 83 false), (257, .fixed 84 false), (203, .fixed 85 false),
  (203, .fixed 86 false), (317, .fixed 88 false), (281, .fixed 89 false), (281, .fixed 90 false), (280, .fixed 92 false),
  (257, .fixed 97 false), (257, .fixed 98 false), (204, .fixed 99 false), (257, .fixed 100 false), (203, .fixed 101 false),
  (203, .fixed 102 false), (317, .fixed 104 false), (281, .fixed 105 false), (281, .fixed 106 false), (280, .fixed 108 false),
  (317, .fixed 112 false), (281, .fixed 113 false), (281, .fixed 114 false), (280, .fixed 116 false), (358, .fixed 120 false),
  (189, .fixed 385 false), (189, .fixed 386 false), (188, .fixed 388 false), (249, .fixed 392 false), (249, .fixed 400 false),
  (249, .fixed 416 false), (249, .fixed 448 false), (22, .fixed 2051 false), (21, .fixed 2053 false), (21, .fixed 2054 false),
  (17701, .fixed 2055 true), (82, .fixed 2057 false), (82, .fixed 2058 false), (81, .fixed 2060 false), (82, .fixed 2065 false),
  (82, .fixed 2066 false), (81, .fixed 2068 false), (142, .fixed 2072 false), (82, .fixed 2081 false), (82, .fixed 2082 false),
  (81, .fixed 2084 false), (142, .fixed 2088 false), (142, .fixed 2096 false), (82, .fixed 2113 false), (82, .fixed 2114 false),
  (81, .fixed 2116 false), (142, .fixed 2120 false), (142, .fixed 2128 false), (142, .fixed 2144 false), (73, .fixed 2432 false),
  (197, .fixed 3584 false), (1009, .known 4031), (1009, .known 4063), (1009, .known 4079), (1009, .known 4087),
  (810, .known 4091), (813, .known 4093), (813, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTwoPairsPeripheralNode12 : ShapeUnsat 12 cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix12 :=
  .leaf cardinalityTwelveSevenTwoPairsPeripheralRows12 (lpPass_from_twelveFast cardinalityTwelveSevenTwoPairsPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTwoPairsPeripheralShape) cardinalityTwelveSevenTwoPairsPeripheralFix12
    cardinalityTwelveSevenTwoPairsPeripheralRows12 cardinalityTwelveSevenTwoPairsPeripheralSlots cardinalityTwelveSevenTwoPairsPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTwoPairsPeripheralNode12
end UnionClosedBoundary.FiniteMask
