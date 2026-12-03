import CardinalityTwelveSevenTwoPairsPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTwoPairsPeripheralRows9 : ShapeLPCombo 12 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (8, .score 5), (8, .score 6), (15, .score 7), (31, .score 11), (10, .union 107 87),
  (50, .union 387 61), (3, .union 387 119), (48, .union 389 111), (5, .union 389 115), (77, .union 389 119),
  (98, .union 389 125), (80, .union 390 121), (150, .union 393 387), (124, .union 394 117), (26, .union 394 387),
  (79, .union 394 393), (37, .union 396 107), (18, .union 396 119), (17, .union 401 47), (10, .union 401 79),
  (58, .union 401 123), (85, .union 402 109), (143, .union 402 401), (16, .union 404 91), (39, .union 404 109),
  (173, .union 404 396), (112, .union 408 87), (71, .union 417 62), (138, .union 418 124), (91, .union 420 417),
  (90, .union 420 418), (116, .union 424 408), (66, .union 424 417), (46, .union 424 420), (80, .union 450 121),
  (149, .union 450 390), (228, .union 452 449), (52, .union 456 47), (228, .union 464 432), (52, .union 480 55),
  (176, .union 480 456), (17, .union 2433 62), (17, .union 2434 121), (17, .union 2436 118), (17, .union 2440 94),
  (17, .union 2448 94), (17, .union 2464 118), (17, .union 2496 79), (149, .union 3585 79), (125, .union 3586 93),
  (24, .union 3586 94), (53, .union 3587 87), (33, .union 3587 91), (59, .union 3588 47), (91, .union 3588 55),
  (87, .union 3589 59), (87, .union 3590 62), (31, .union 3592 55), (119, .union 3592 94), (80, .union 3593 31),
  (7, .union 3593 109), (47, .union 3594 47), (40, .union 3594 61), (87, .union 3596 61), (127, .union 3600 91),
  (23, .union 3600 93), (77, .union 3601 107), (9, .union 3601 118), (56, .union 3602 63), (31, .union 3602 122),
  (87, .union 3604 103), (87, .union 3608 103), (98, .union 3616 95), (51, .union 3616 107), (28, .union 3617 93),
  (59, .union 3617 110), (42, .union 3618 63), (44, .union 3618 109), (87, .union 3620 118), (50, .union 3624 117),
  (36, .union 3624 124), (2, .union 3632 59), (84, .union 3632 115), (1, .union 3648 103), (50, .union 3648 111),
  (98, .union 3648 126), (87, .union 3649 59), (47, .union 3650 118), (40, .union 3650 123), (87, .union 3652 122),
  (87, .union 3656 110), (30, .union 3664 110), (57, .union 3664 122), (87, .union 3680 115), (94, .union 3968 31),
  (2, .union 3969 117), (2, .union 3970 62), (2, .union 3972 31), (2, .union 3976 122), (2, .union 3984 55),
  (2, .union 4000 103), (2, .union 4032 124), (238, .fixed 7 false), (238, .fixed 11 false), (238, .fixed 13 false),
  (238, .fixed 14 false), (222, .fixed 15 false), (238, .fixed 19 false), (238, .fixed 21 false), (238, .fixed 22 false),
  (222, .fixed 23 false), (238, .fixed 25 false), (238, .fixed 26 false), (222, .fixed 27 false), (238, .fixed 28 false),
  (222, .fixed 29 false), (222, .fixed 30 false), (238, .fixed 35 false), (238, .fixed 37 false), (238, .fixed 38 false),
  (222, .fixed 39 false), (238, .fixed 41 false), (238, .fixed 42 false), (222, .fixed 43 false), (238, .fixed 44 false),
  (222, .fixed 45 false), (222, .fixed 46 false), (238, .fixed 49 false), (238, .fixed 50 false), (222, .fixed 51 false),
  (238, .fixed 52 false), (222, .fixed 53 false), (222, .fixed 54 false), (238, .fixed 56 false), (222, .fixed 57 false),
  (222, .fixed 58 false), (222, .fixed 60 false), (238, .fixed 67 false), (238, .fixed 69 false), (238, .fixed 70 false),
  (222, .fixed 71 false), (238, .fixed 73 false), (238, .fixed 74 false), (222, .fixed 75 false), (238, .fixed 76 false),
  (222, .fixed 77 false), (222, .fixed 78 false), (238, .fixed 81 false), (238, .fixed 82 false), (222, .fixed 83 false),
  (238, .fixed 84 false), (222, .fixed 85 false), (222, .fixed 86 false), (238, .fixed 88 false), (222, .fixed 89 false),
  (222, .fixed 90 false), (222, .fixed 92 false), (238, .fixed 97 false), (238, .fixed 98 false), (222, .fixed 99 false),
  (238, .fixed 100 false), (222, .fixed 101 false), (222, .fixed 102 false), (238, .fixed 104 false), (222, .fixed 105 false),
  (222, .fixed 106 false), (222, .fixed 108 false), (238, .fixed 112 false), (222, .fixed 113 false), (222, .fixed 114 false),
  (222, .fixed 116 false), (222, .fixed 120 false), (243, .fixed 385 false), (243, .fixed 386 false), (243, .fixed 388 false),
  (183, .fixed 391 false), (243, .fixed 392 false), (437, .fixed 395 false), (183, .fixed 397 false), (183, .fixed 398 false),
  (107, .fixed 399 false), (243, .fixed 400 false), (326, .fixed 403 false), (183, .fixed 405 false), (183, .fixed 406 false),
  (107, .fixed 407 false), (183, .fixed 409 false), (183, .fixed 410 false), (107, .fixed 411 false), (356, .fixed 412 false),
  (107, .fixed 413 false), (107, .fixed 414 false), (243, .fixed 416 false), (183, .fixed 419 false), (274, .fixed 421 false),
  (274, .fixed 422 false), (107, .fixed 423 false), (249, .fixed 425 false), (183, .fixed 426 false), (107, .fixed 427 false),
  (229, .fixed 428 false), (107, .fixed 429 false), (107, .fixed 430 false), (183, .fixed 433 false), (183, .fixed 434 false),
  (107, .fixed 435 false), (183, .fixed 436 false), (107, .fixed 437 false), (107, .fixed 438 false), (299, .fixed 440 false),
  (107, .fixed 441 false), (107, .fixed 442 false), (107, .fixed 444 false), (243, .fixed 448 false), (183, .fixed 451 false),
  (411, .fixed 453 false), (332, .fixed 454 false), (107, .fixed 455 false), (183, .fixed 457 false), (183, .fixed 458 false),
  (107, .fixed 459 false), (183, .fixed 460 false), (107, .fixed 461 false), (107, .fixed 462 false), (183, .fixed 465 false),
  (183, .fixed 466 false), (107, .fixed 467 false), (183, .fixed 468 false), (107, .fixed 469 false), (107, .fixed 470 false),
  (183, .fixed 472 false), (107, .fixed 473 false), (107, .fixed 474 false), (107, .fixed 476 false), (183, .fixed 481 false),
  (183, .fixed 482 false), (107, .fixed 483 false), (183, .fixed 484 false), (107, .fixed 485 false), (107, .fixed 486 false),
  (359, .fixed 488 false), (107, .fixed 489 false), (107, .fixed 490 false), (107, .fixed 492 false), (411, .fixed 496 false),
  (107, .fixed 497 false), (107, .fixed 498 false), (107, .fixed 500 false), (107, .fixed 504 false), (73, .fixed 2051 false),
  (73, .fixed 2053 false), (73, .fixed 2054 false), (11, .fixed 2055 false), (73, .fixed 2057 false), (73, .fixed 2058 false),
  (11, .fixed 2059 false), (73, .fixed 2060 false), (11, .fixed 2061 false), (11, .fixed 2062 false), (73, .fixed 2065 false),
  (73, .fixed 2066 false), (11, .fixed 2067 false), (73, .fixed 2068 false), (11, .fixed 2069 false), (11, .fixed 2070 false),
  (73, .fixed 2072 false), (11, .fixed 2073 false), (11, .fixed 2074 false), (11, .fixed 2076 false), (73, .fixed 2081 false),
  (73, .fixed 2082 false), (11, .fixed 2083 false), (73, .fixed 2084 false), (11, .fixed 2085 false), (11, .fixed 2086 false),
  (73, .fixed 2088 false), (11, .fixed 2089 false), (11, .fixed 2090 false), (11, .fixed 2092 false), (73, .fixed 2096 false),
  (11, .fixed 2097 false), (11, .fixed 2098 false), (11, .fixed 2100 false), (11, .fixed 2104 false), (73, .fixed 2113 false),
  (73, .fixed 2114 false), (11, .fixed 2115 false), (73, .fixed 2116 false), (11, .fixed 2117 false), (11, .fixed 2118 false),
  (73, .fixed 2120 false), (11, .fixed 2121 false), (11, .fixed 2122 false), (11, .fixed 2124 false), (73, .fixed 2128 false),
  (11, .fixed 2129 false), (11, .fixed 2130 false), (11, .fixed 2132 false), (11, .fixed 2136 false), (73, .fixed 2144 false),
  (11, .fixed 2145 false), (11, .fixed 2146 false), (11, .fixed 2148 false), (11, .fixed 2152 false), (11, .fixed 2160 false),
  (78, .fixed 2432 false), (181, .fixed 3584 false), (923, .known 4031), (923, .known 4063), (923, .known 4079),
  (923, .known 4087), (923, .known 4091), (923, .known 4093), (923, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTwoPairsPeripheralNode9 : ShapeUnsat 12 cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix9 :=
  .leaf cardinalityTwelveSevenTwoPairsPeripheralRows9 (lpPass_from_twelveFast cardinalityTwelveSevenTwoPairsPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTwoPairsPeripheralShape) cardinalityTwelveSevenTwoPairsPeripheralFix9
    cardinalityTwelveSevenTwoPairsPeripheralRows9 cardinalityTwelveSevenTwoPairsPeripheralSlots cardinalityTwelveSevenTwoPairsPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTwoPairsPeripheralNode9
end UnionClosedBoundary.FiniteMask
