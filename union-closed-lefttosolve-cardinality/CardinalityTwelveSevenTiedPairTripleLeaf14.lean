import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows14 : ShapeLPCombo 12 := [
  (7, .score 0), (7, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (7, .score 5), (7, .score 6), (14, .score 7), (41, .score 9), (68, .union 45 15),
  (14, .union 46 27), (61, .union 57 30), (7, .union 60 57), (24, .union 71 39), (44, .union 75 27),
  (30, .union 83 46), (16, .union 83 54), (58, .union 85 23), (20, .union 86 29), (53, .union 86 53),
  (6, .union 86 54), (3, .union 89 75), (17, .union 92 30), (27, .union 92 58), (25, .union 99 43),
  (46, .union 101 54), (10, .union 102 23), (34, .union 106 29), (33, .union 106 105), (10, .union 108 27),
  (69, .union 108 78), (12, .union 113 51), (15, .union 113 53), (26, .union 396 116), (43, .union 402 116),
  (203, .union 3584 15), (203, .union 3584 23), (203, .union 3584 27), (189, .union 3584 29), (176, .union 3584 30),
  (257, .union 3584 31), (216, .union 3584 39), (216, .union 3584 43), (203, .union 3584 45), (189, .union 3584 46),
  (314, .union 3584 47), (216, .union 3584 51), (203, .union 3584 53), (189, .union 3584 54), (247, .union 3584 55),
  (203, .union 3584 57), (189, .union 3584 58), (247, .union 3584 59), (176, .union 3584 60), (264, .union 3584 61),
  (266, .union 3584 62), (283, .union 3584 63), (216, .union 3584 71), (216, .union 3584 75), (203, .union 3584 77),
  (189, .union 3584 78), (247, .union 3584 79), (216, .union 3584 83), (203, .union 3584 85), (189, .union 3584 86),
  (305, .union 3584 87), (203, .union 3584 89), (189, .union 3584 90), (293, .union 3584 91), (225, .union 3584 92),
  (257, .union 3584 93), (284, .union 3584 94), (229, .union 3584 95), (229, .union 3584 99), (216, .union 3584 101),
  (203, .union 3584 102), (292, .union 3584 103), (216, .union 3584 105), (203, .union 3584 106), (295, .union 3584 107),
  (189, .union 3584 108), (247, .union 3584 109), (326, .union 3584 110), (197, .union 3584 111), (216, .union 3584 113),
  (203, .union 3584 114), (249, .union 3584 115), (189, .union 3584 116), (349, .union 3584 117), (263, .union 3584 118),
  (511, .union 3584 119), (189, .union 3584 120), (247, .union 3584 121), (257, .union 3584 122), (197, .union 3584 123),
  (266, .union 3584 124), (208, .union 3584 125), (247, .union 3584 126), (208, .union 3584 127), (245, .union 3584 387),
  (253, .union 3584 389), (242, .union 3584 390), (226, .union 3584 391), (253, .union 3584 393), (261, .union 3584 394),
  (226, .union 3584 395), (243, .union 3584 396), (235, .union 3584 397), (245, .union 3584 398), (183, .union 3584 399),
  (253, .union 3584 401), (218, .union 3584 402), (226, .union 3584 403), (269, .union 3584 404), (235, .union 3584 405),
  (245, .union 3584 406), (183, .union 3584 407), (269, .union 3584 408), (235, .union 3584 409), (245, .union 3584 410),
  (183, .union 3584 411), (255, .union 3584 412), (195, .union 3584 413), (206, .union 3584 414), (118, .union 3584 415),
  (245, .union 3584 417), (253, .union 3584 418), (216, .union 3584 419), (261, .union 3584 420), (226, .union 3584 421),
  (235, .union 3584 422), (172, .union 3584 423), (261, .union 3584 424), (226, .union 3584 425), (235, .union 3584 426),
  (172, .union 3584 427), (245, .union 3584 428), (183, .union 3584 429), (195, .union 3584 430), (261, .union 3584 432),
  (226, .union 3584 433), (235, .union 3584 434), (172, .union 3584 435), (245, .union 3584 436), (183, .union 3584 437),
  (195, .union 3584 438), (245, .union 3584 440), (183, .union 3584 441), (195, .union 3584 442), (105, .union 3584 443),
  (206, .union 3584 444), (118, .union 3584 445), (245, .union 3584 449), (253, .union 3584 450), (216, .union 3584 451),
  (261, .union 3584 452), (226, .union 3584 453), (235, .union 3584 454), (172, .union 3584 455), (261, .union 3584 456),
  (226, .union 3584 457), (235, .union 3584 458), (172, .union 3584 459), (245, .union 3584 460), (183, .union 3584 461),
  (195, .union 3584 462), (105, .union 3584 463), (218, .union 3584 464), (226, .union 3584 465), (235, .union 3584 466),
  (172, .union 3584 467), (245, .union 3584 468), (183, .union 3584 469), (195, .union 3584 470), (245, .union 3584 472),
  (183, .union 3584 473), (195, .union 3584 474), (206, .union 3584 476), (132, .union 3584 478), (253, .union 3584 480),
  (216, .union 3584 481), (226, .union 3584 482), (160, .union 3584 483), (235, .union 3584 484), (172, .union 3584 485),
  (183, .union 3584 486), (235, .union 3584 488), (172, .union 3584 489), (183, .union 3584 490), (195, .union 3584 492),
  (118, .union 3584 494), (235, .union 3584 496), (172, .union 3584 497), (183, .union 3584 498), (195, .union 3584 500),
  (105, .union 3584 501), (161, .union 3584 502), (195, .union 3584 504), (158, .union 3584 508), (11, .union 3585 46),
  (49, .union 3585 102), (56, .union 3586 89), (13, .union 3586 105), (9, .union 3588 89), (15, .union 3588 90),
  (52, .union 3588 114), (10, .union 3590 113), (23, .union 3592 39), (20, .union 3592 54), (10, .union 3594 116),
  (20, .union 3596 390), (68, .union 3600 77), (9, .union 3600 102), (10, .union 3602 113), (14, .union 3604 120),
  (20, .union 3608 78), (32, .union 3616 30), (23, .union 3616 71), (10, .union 3620 90), (10, .union 3624 85),
  (10, .union 3632 86), (8, .union 3648 46), (35, .union 3648 51), (18, .union 3648 60), (10, .union 3652 120),
  (10, .union 3656 114), (10, .union 3664 108), (6, .union 3676 114), (43, .union 3676 464), (6, .union 3973 3592),
  (23, .union 3974 58), (21, .union 3977 43), (5, .union 3978 3604), (38, .union 3980 3978), (21, .union 3985 60),
  (21, .union 3988 58), (43, .union 3988 120), (64, .union 3992 60), (21, .union 4002 90), (34, .union 4004 29),
  (8, .union 4004 3648), (26, .union 4008 46), (17, .union 4008 92), (28, .union 4016 3592), (15, .union 4016 3973),
  (21, .union 4034 120), (43, .union 4036 90), (18, .union 4040 58), (13, .union 4040 3616), (10, .union 4064 116),
  (11, .union 4064 4040), (261, .fixed 7 false), (261, .fixed 11 false), (268, .fixed 13 false), (274, .fixed 14 false),
  (261, .fixed 19 false), (268, .fixed 21 false), (274, .fixed 22 false), (268, .fixed 25 false), (274, .fixed 26 false),
  (280, .fixed 28 false), (255, .fixed 35 false), (261, .fixed 37 false), (268, .fixed 38 false), (261, .fixed 41 false),
  (268, .fixed 42 false), (274, .fixed 44 false), (261, .fixed 49 false), (268, .fixed 50 false), (274, .fixed 52 false),
  (274, .fixed 56 false), (255, .fixed 67 false), (261, .fixed 69 false), (268, .fixed 70 false), (261, .fixed 73 false),
  (268, .fixed 74 false), (274, .fixed 76 false), (261, .fixed 81 false), (268, .fixed 82 false), (274, .fixed 84 false),
  (274, .fixed 88 false), (255, .fixed 97 false), (261, .fixed 98 false), (268, .fixed 100 false), (268, .fixed 104 false),
  (268, .fixed 112 false), (248, .fixed 385 false), (254, .fixed 386 false), (260, .fixed 388 false), (260, .fixed 392 false),
  (260, .fixed 400 false), (254, .fixed 416 false), (254, .fixed 448 false), (35884, .fixed 3584 true), (948, .known 4031),
  (948, .known 4063), (969, .known 4079), (969, .known 4087), (969, .known 4091), (948, .known 4093),
  (928, .known 4094), (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode14 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix14 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows14 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix14
    cardinalityTwelveSevenTiedPairTripleRows14 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode14
end UnionClosedBoundary.FiniteMask
