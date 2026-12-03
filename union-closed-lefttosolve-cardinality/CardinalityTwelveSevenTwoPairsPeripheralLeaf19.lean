import CardinalityTwelveSevenTwoPairsPeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTwoPairsPeripheralRows19 : ShapeLPCombo 12 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (5, .score 5), (5, .score 6), (13, .score 7), (43, .score 11), (28, .union 53 46),
  (25, .union 58 53), (47, .union 60 43), (47, .union 71 51), (5, .union 75 30), (28, .union 75 58),
  (12, .union 77 39), (5, .union 78 29), (53, .union 85 57), (25, .union 90 46), (28, .union 90 83),
  (53, .union 101 89), (47, .union 101 92), (53, .union 102 45), (11, .union 105 92), (45, .union 105 102),
  (35, .union 106 39), (11, .union 106 60), (5, .union 389 127), (5, .union 390 127), (5, .union 393 127),
  (5, .union 394 127), (11, .union 396 127), (5, .union 401 127), (5, .union 402 127), (11, .union 404 127),
  (11, .union 408 127), (8, .union 424 113), (253, .union 3584 15), (253, .union 3584 23), (253, .union 3584 27),
  (250, .union 3584 29), (250, .union 3584 30), (224, .union 3584 31), (224, .union 3584 39), (224, .union 3584 43),
  (220, .union 3584 45), (220, .union 3584 46), (246, .union 3584 47), (224, .union 3584 51), (220, .union 3584 53),
  (220, .union 3584 54), (246, .union 3584 55), (220, .union 3584 57), (220, .union 3584 58), (246, .union 3584 59),
  (217, .union 3584 60), (248, .union 3584 61), (248, .union 3584 62), (293, .union 3584 63), (224, .union 3584 71),
  (224, .union 3584 75), (220, .union 3584 77), (220, .union 3584 78), (246, .union 3584 79), (224, .union 3584 83),
  (220, .union 3584 85), (220, .union 3584 86), (246, .union 3584 87), (220, .union 3584 89), (220, .union 3584 90),
  (274, .union 3584 91), (217, .union 3584 92), (248, .union 3584 93), (248, .union 3584 94), (205, .union 3584 95),
  (194, .union 3584 99), (191, .union 3584 101), (191, .union 3584 102), (267, .union 3584 103), (191, .union 3584 105),
  (191, .union 3584 106), (267, .union 3584 107), (188, .union 3584 108), (270, .union 3584 109), (270, .union 3584 110),
  (363, .union 3584 111), (191, .union 3584 113), (191, .union 3584 114), (267, .union 3584 115), (188, .union 3584 116),
  (270, .union 3584 117), (270, .union 3584 118), (266, .union 3584 119), (188, .union 3584 120), (270, .union 3584 121),
  (270, .union 3584 122), (247, .union 3584 123), (272, .union 3584 124), (385, .union 3584 125), (258, .union 3584 126),
  (253, .union 3584 387), (250, .union 3584 389), (250, .union 3584 390), (224, .union 3584 391), (250, .union 3584 393),
  (250, .union 3584 394), (224, .union 3584 395), (246, .union 3584 396), (227, .union 3584 397), (227, .union 3584 398),
  (168, .union 3584 399), (250, .union 3584 401), (250, .union 3584 402), (224, .union 3584 403), (246, .union 3584 404),
  (227, .union 3584 405), (227, .union 3584 406), (168, .union 3584 407), (246, .union 3584 408), (227, .union 3584 409),
  (227, .union 3584 410), (168, .union 3584 411), (229, .union 3584 412), (171, .union 3584 413), (171, .union 3584 414),
  (273, .union 3584 417), (273, .union 3584 418), (246, .union 3584 419), (275, .union 3584 420), (248, .union 3584 421),
  (248, .union 3584 422), (194, .union 3584 423), (261, .union 3584 424), (248, .union 3584 425), (248, .union 3584 426),
  (194, .union 3584 427), (251, .union 3584 428), (197, .union 3584 429), (197, .union 3584 430), (115, .union 3584 431),
  (275, .union 3584 432), (248, .union 3584 433), (248, .union 3584 434), (194, .union 3584 435), (251, .union 3584 436),
  (197, .union 3584 437), (197, .union 3584 438), (251, .union 3584 440), (197, .union 3584 441), (197, .union 3584 442),
  (115, .union 3584 443), (200, .union 3584 444), (273, .union 3584 449), (273, .union 3584 450), (246, .union 3584 451),
  (275, .union 3584 452), (248, .union 3584 453), (248, .union 3584 454), (194, .union 3584 455), (275, .union 3584 456),
  (248, .union 3584 457), (248, .union 3584 458), (194, .union 3584 459), (251, .union 3584 460), (197, .union 3584 461),
  (197, .union 3584 462), (239, .union 3584 464), (248, .union 3584 465), (248, .union 3584 466), (194, .union 3584 467),
  (251, .union 3584 468), (197, .union 3584 469), (197, .union 3584 470), (251, .union 3584 472), (197, .union 3584 473),
  (197, .union 3584 474), (200, .union 3584 476), (118, .union 3584 477), (118, .union 3584 478), (293, .union 3584 480),
  (270, .union 3584 481), (270, .union 3584 482), (219, .union 3584 483), (272, .union 3584 484), (222, .union 3584 485),
  (222, .union 3584 486), (144, .union 3584 487), (272, .union 3584 488), (222, .union 3584 489), (222, .union 3584 490),
  (225, .union 3584 492), (148, .union 3584 493), (148, .union 3584 494), (272, .union 3584 496), (222, .union 3584 497),
  (222, .union 3584 498), (144, .union 3584 499), (225, .union 3584 500), (148, .union 3584 501), (148, .union 3584 502),
  (225, .union 3584 504), (155, .union 3584 505), (148, .union 3584 506), (151, .union 3584 508), (97, .union 3584 2085),
  (6, .union 3584 2432), (94, .union 3584 2464), (47, .union 3585 78), (16, .union 3586 77), (36, .union 3586 464),
  (54, .union 3588 106), (53, .union 3592 54), (54, .union 3600 108), (19, .union 3616 83), (53, .union 3616 86),
  (2, .union 3620 113), (2, .union 3624 127), (2, .union 3632 127), (72, .union 3648 127), (2, .union 3652 127),
  (2, .union 3656 102), (2, .union 3664 99), (24, .union 3680 77), (53, .union 4001 113), (53, .union 4002 116),
  (16, .union 4004 108), (42, .union 4004 114), (44, .union 4008 105), (58, .union 4016 114), (53, .union 4033 116),
  (35, .union 4034 108), (18, .union 4034 113), (53, .union 4036 99), (5, .union 4036 3585), (19, .union 4040 113),
  (39, .union 4040 120), (14, .union 4048 75), (6, .union 4048 424), (2, .union 4048 3592), (39, .union 4064 99),
  (66, .union 4064 120), (255, .fixed 7 false), (255, .fixed 11 false), (257, .fixed 13 false), (257, .fixed 14 false),
  (255, .fixed 19 false), (257, .fixed 21 false), (257, .fixed 22 false), (257, .fixed 25 false), (257, .fixed 26 false),
  (258, .fixed 28 false), (269, .fixed 35 false), (271, .fixed 37 false), (271, .fixed 38 false), (271, .fixed 41 false),
  (271, .fixed 42 false), (272, .fixed 44 false), (271, .fixed 49 false), (271, .fixed 50 false), (272, .fixed 52 false),
  (272, .fixed 56 false), (269, .fixed 67 false), (271, .fixed 69 false), (271, .fixed 70 false), (271, .fixed 73 false),
  (271, .fixed 74 false), (272, .fixed 76 false), (271, .fixed 81 false), (271, .fixed 82 false), (272, .fixed 84 false),
  (272, .fixed 88 false), (284, .fixed 97 false), (284, .fixed 98 false), (286, .fixed 100 false), (286, .fixed 104 false),
  (286, .fixed 112 false), (257, .fixed 385 false), (257, .fixed 386 false), (258, .fixed 388 false), (258, .fixed 392 false),
  (258, .fixed 400 false), (272, .fixed 416 false), (272, .fixed 448 false), (3, .fixed 2051 false), (4, .fixed 2053 false),
  (4, .fixed 2054 false), (4, .fixed 2057 false), (4, .fixed 2058 false), (6, .fixed 2060 false), (4, .fixed 2065 false),
  (4, .fixed 2066 false), (6, .fixed 2068 false), (6, .fixed 2072 false), (18, .fixed 2081 false), (18, .fixed 2082 false),
  (20, .fixed 2084 false), (20, .fixed 2088 false), (20, .fixed 2096 false), (18, .fixed 2113 false), (18, .fixed 2114 false),
  (20, .fixed 2116 false), (20, .fixed 2120 false), (20, .fixed 2128 false), (33, .fixed 2144 false), (37982, .fixed 3584 true),
  (990, .known 4031), (990, .known 4063), (945, .known 4079), (945, .known 4087), (945, .known 4091),
  (940, .known 4093), (940, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTwoPairsPeripheralNode19 : ShapeUnsat 12 cardinalityTwelveSevenTwoPairsPeripheralShape cardinalityTwelveSevenTwoPairsPeripheralFix19 :=
  .leaf cardinalityTwelveSevenTwoPairsPeripheralRows19 (lpPass_from_twelveFast cardinalityTwelveSevenTwoPairsPeripheralShape (shapeKnown 12 cardinalityTwelveSevenTwoPairsPeripheralShape) cardinalityTwelveSevenTwoPairsPeripheralFix19
    cardinalityTwelveSevenTwoPairsPeripheralRows19 cardinalityTwelveSevenTwoPairsPeripheralSlots cardinalityTwelveSevenTwoPairsPeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTwoPairsPeripheralNode19
end UnionClosedBoundary.FiniteMask
