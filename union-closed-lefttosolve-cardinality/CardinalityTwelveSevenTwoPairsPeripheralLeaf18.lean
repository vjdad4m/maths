import CardinalityTwelveSevenTwoPairsPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTwoPairsPeripheralRows18 : ShapeLPCombo 12 := [
  (4, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (4, .score 4),
  (4, .score 5), (4, .score 6), (34, .score 7), (39, .score 11), (358, .union 2432 15),
  (358, .union 2432 23), (358, .union 2432 27), (358, .union 2432 29), (358, .union 2432 30), (383, .union 2432 31),
  (358, .union 2432 39), (358, .union 2432 43), (358, .union 2432 45), (358, .union 2432 46), (383, .union 2432 47),
  (358, .union 2432 51), (358, .union 2432 53), (358, .union 2432 54), (383, .union 2432 55), (358, .union 2432 57),
  (358, .union 2432 58), (383, .union 2432 59), (358, .union 2432 60), (383, .union 2432 61), (383, .union 2432 62),
  (393, .union 2432 63), (358, .union 2432 71), (358, .union 2432 75), (358, .union 2432 77), (358, .union 2432 78),
  (383, .union 2432 79), (358, .union 2432 83), (358, .union 2432 85), (358, .union 2432 86), (383, .union 2432 87),
  (358, .union 2432 89), (358, .union 2432 90), (383, .union 2432 91), (358, .union 2432 92), (383, .union 2432 93),
  (383, .union 2432 94), (393, .union 2432 95), (358, .union 2432 99), (358, .union 2432 101), (358, .union 2432 102),
  (383, .union 2432 103), (358, .union 2432 105), (358, .union 2432 106), (383, .union 2432 107), (358, .union 2432 108),
  (383, .union 2432 109), (383, .union 2432 110), (393, .union 2432 111), (358, .union 2432 113), (358, .union 2432 114),
  (383, .union 2432 115), (358, .union 2432 116), (383, .union 2432 117), (383, .union 2432 118), (393, .union 2432 119),
  (358, .union 2432 120), (383, .union 2432 121), (383, .union 2432 122), (393, .union 2432 123), (383, .union 2432 124),
  (393, .union 2432 125), (393, .union 2432 126), (386, .union 2432 127), (126, .union 2432 387), (126, .union 2432 389),
  (126, .union 2432 390), (100, .union 2432 391), (126, .union 2432 393), (126, .union 2432 394), (100, .union 2432 395),
  (126, .union 2432 396), (100, .union 2432 397), (100, .union 2432 398), (58, .union 2432 399), (126, .union 2432 401),
  (126, .union 2432 402), (100, .union 2432 403), (126, .union 2432 404), (100, .union 2432 405), (100, .union 2432 406),
  (58, .union 2432 407), (126, .union 2432 408), (351, .union 2432 409), (100, .union 2432 410), (58, .union 2432 411),
  (100, .union 2432 412), (58, .union 2432 413), (58, .union 2432 414), (283, .union 2432 417), (126, .union 2432 418),
  (100, .union 2432 419), (126, .union 2432 420), (100, .union 2432 421), (100, .union 2432 422), (58, .union 2432 423),
  (126, .union 2432 424), (100, .union 2432 425), (100, .union 2432 426), (58, .union 2432 427), (100, .union 2432 428),
  (58, .union 2432 429), (58, .union 2432 430), (126, .union 2432 432), (100, .union 2432 433), (100, .union 2432 434),
  (58, .union 2432 435), (100, .union 2432 436), (58, .union 2432 437), (58, .union 2432 438), (100, .union 2432 440),
  (58, .union 2432 441), (58, .union 2432 442), (58, .union 2432 444), (283, .union 2432 449), (126, .union 2432 450),
  (100, .union 2432 451), (126, .union 2432 452), (351, .union 2432 453), (100, .union 2432 454), (58, .union 2432 455),
  (126, .union 2432 456), (100, .union 2432 457), (100, .union 2432 458), (58, .union 2432 459), (100, .union 2432 460),
  (58, .union 2432 461), (58, .union 2432 462), (126, .union 2432 464), (100, .union 2432 465), (100, .union 2432 466),
  (58, .union 2432 467), (100, .union 2432 468), (58, .union 2432 469), (58, .union 2432 470), (100, .union 2432 472),
  (58, .union 2432 473), (58, .union 2432 474), (58, .union 2432 476), (126, .union 2432 480), (100, .union 2432 481),
  (100, .union 2432 482), (58, .union 2432 483), (100, .union 2432 484), (58, .union 2432 485), (58, .union 2432 486),
  (100, .union 2432 488), (58, .union 2432 489), (58, .union 2432 490), (58, .union 2432 492), (100, .union 2432 496),
  (58, .union 2432 497), (58, .union 2432 498), (58, .union 2432 500), (58, .union 2432 504), (45, .union 2432 2055),
  (45, .union 2432 2059), (295, .union 2432 2061), (45, .union 2432 2062), (45, .union 2432 2067), (45, .union 2432 2069),
  (45, .union 2432 2070), (45, .union 2432 2073), (45, .union 2432 2074), (45, .union 2432 2076), (45, .union 2432 2083),
  (45, .union 2432 2085), (45, .union 2432 2086), (45, .union 2432 2089), (45, .union 2432 2090), (45, .union 2432 2092),
  (45, .union 2432 2097), (45, .union 2432 2098), (45, .union 2432 2100), (45, .union 2432 2104), (45, .union 2432 2115),
  (45, .union 2432 2117), (45, .union 2432 2118), (45, .union 2432 2121), (45, .union 2432 2122), (45, .union 2432 2124),
  (45, .union 2432 2129), (45, .union 2432 2130), (45, .union 2432 2132), (45, .union 2432 2136), (45, .union 2432 2145),
  (45, .union 2432 2146), (45, .union 2432 2148), (45, .union 2432 2152), (45, .union 2432 2160), (115, .union 3585 2432),
  (115, .union 3586 2432), (87, .union 3587 2432), (115, .union 3588 2432), (87, .union 3589 2432), (87, .union 3590 2432),
  (42, .union 3591 2432), (115, .union 3592 2432), (87, .union 3593 2432), (87, .union 3594 2432), (42, .union 3595 2432),
  (87, .union 3596 2432), (42, .union 3597 2432), (42, .union 3598 2432), (115, .union 3600 2432), (87, .union 3601 2432),
  (87, .union 3602 2432), (42, .union 3603 2432), (87, .union 3604 2432), (42, .union 3605 2432), (42, .union 3606 2432),
  (87, .union 3608 2432), (42, .union 3609 2432), (42, .union 3610 2432), (42, .union 3612 2432), (115, .union 3616 2432),
  (87, .union 3617 2432), (87, .union 3618 2432), (42, .union 3619 2432), (87, .union 3620 2432), (42, .union 3621 2432),
  (42, .union 3622 2432), (87, .union 3624 2432), (42, .union 3625 2432), (42, .union 3626 2432), (42, .union 3628 2432),
  (87, .union 3632 2432), (42, .union 3633 2432), (42, .union 3634 2432), (42, .union 3636 2432), (42, .union 3640 2432),
  (115, .union 3648 2432), (87, .union 3649 2432), (87, .union 3650 2432), (42, .union 3651 2432), (87, .union 3652 2432),
  (42, .union 3653 2432), (42, .union 3654 2432), (87, .union 3656 2432), (42, .union 3657 2432), (42, .union 3658 2432),
  (42, .union 3660 2432), (87, .union 3664 2432), (42, .union 3665 2432), (42, .union 3666 2432), (42, .union 3668 2432),
  (42, .union 3672 2432), (87, .union 3680 2432), (42, .union 3681 2432), (42, .union 3682 2432), (42, .union 3684 2432),
  (42, .union 3688 2432), (42, .union 3696 2432), (317, .fixed 7 false), (317, .fixed 11 false), (317, .fixed 13 false),
  (317, .fixed 14 false), (317, .fixed 19 false), (317, .fixed 21 false), (317, .fixed 22 false), (317, .fixed 25 false),
  (317, .fixed 26 false), (317, .fixed 28 false), (317, .fixed 35 false), (317, .fixed 37 false), (317, .fixed 38 false),
  (317, .fixed 41 false), (317, .fixed 42 false), (317, .fixed 44 false), (317, .fixed 49 false), (317, .fixed 50 false),
  (317, .fixed 52 false), (317, .fixed 56 false), (317, .fixed 67 false), (317, .fixed 69 false), (317, .fixed 70 false),
  (317, .fixed 73 false), (317, .fixed 74 false), (317, .fixed 76 false), (317, .fixed 81 false), (317, .fixed 82 false),
  (317, .fixed 84 false), (317, .fixed 88 false), (317, .fixed 97 false), (317, .fixed 98 false), (317, .fixed 100 false),
  (317, .fixed 104 false), (317, .fixed 112 false), (137, .fixed 385 false), (137, .fixed 386 false), (137, .fixed 388 false),
  (137, .fixed 392 false), (137, .fixed 400 false), (137, .fixed 416 false), (137, .fixed 448 false), (73, .fixed 2051 false),
  (73, .fixed 2053 false), (73, .fixed 2054 false), (73, .fixed 2057 false), (73, .fixed 2058 false), (73, .fixed 2060 false),
  (73, .fixed 2065 false), (73, .fixed 2066 false), (73, .fixed 2068 false), (73, .fixed 2072 false), (73, .fixed 2081 false),
  (73, .fixed 2082 false), (73, .fixed 2084 false), (73, .fixed 2088 false), (73, .fixed 2096 false), (73, .fixed 2113 false),
  (73, .fixed 2114 false), (73, .fixed 2116 false), (73, .fixed 2120 false), (73, .fixed 2128 false), (73, .fixed 2144 false),
  (38735, .fixed 2432 true), (128, .fixed 3584 false), (1009, .known 4031), (1009, .known 4063), (1009, .known 4079),
  (1009, .known 4087), (1009, .known 4091), (1009, .known 4093), (1009, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTwoPairsPeripheralNode18 : ShapeUnsat 12 cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix18 :=
  .leaf cardinalityTwelveSevenTwoPairsPeripheralRows18 (lpPass_from_twelveFast cardinalityTwelveSevenTwoPairsPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTwoPairsPeripheralShape) cardinalityTwelveSevenTwoPairsPeripheralFix18
    cardinalityTwelveSevenTwoPairsPeripheralRows18 cardinalityTwelveSevenTwoPairsPeripheralSlots cardinalityTwelveSevenTwoPairsPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTwoPairsPeripheralNode18
end UnionClosedBoundary.FiniteMask
