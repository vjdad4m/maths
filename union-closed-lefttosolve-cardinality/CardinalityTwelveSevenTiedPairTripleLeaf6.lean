import CardinalityTwelveSevenTiedPairTripleSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleRows6 : ShapeLPCombo 12 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (9, .score 6), (8, .score 7), (29, .score 9), (75, .union 79 59),
  (51, .union 103 31), (106, .union 387 61), (53, .union 387 62), (103, .union 389 115), (41, .union 389 121),
  (9, .union 390 121), (106, .union 390 124), (98, .union 393 117), (106, .union 393 118), (28, .union 396 87),
  (56, .union 401 103), (176, .union 420 418), (87, .union 424 420), (20, .union 432 93), (40, .union 432 389),
  (176, .union 432 424), (262, .union 450 449), (229, .union 456 452), (34, .union 464 452), (229, .union 480 464),
  (106, .union 3585 47), (54, .union 3585 55), (56, .union 3586 31), (20, .union 3586 91), (8, .union 3586 117),
  (23, .union 3586 387), (14, .union 3587 93), (20, .union 3587 107), (20, .union 3587 109), (34, .union 3587 480),
  (58, .union 3588 393), (103, .union 3588 394), (27, .union 3589 389), (60, .union 3589 390), (21, .union 3590 55),
  (66, .union 3590 401), (31, .union 3592 59), (3, .union 3592 115), (27, .union 3592 394), (46, .union 3592 404),
  (27, .union 3592 408), (27, .union 3592 456), (87, .union 3593 394), (87, .union 3594 402), (87, .union 3596 390),
  (134, .union 3600 396), (27, .union 3600 432), (87, .union 3601 402), (20, .union 3602 110), (66, .union 3602 401),
  (56, .union 3604 121), (27, .union 3604 404), (4, .union 3604 408), (51, .union 3608 389), (36, .union 3608 402),
  (106, .union 3616 94), (54, .union 3616 408), (35, .union 3617 404), (28, .union 3617 408), (87, .union 3618 408),
  (11, .union 3620 408), (76, .union 3620 417), (36, .union 3624 62), (51, .union 3624 408), (87, .union 3632 417),
  (31, .union 3648 79), (106, .union 3648 122), (23, .union 3648 3617), (87, .union 3649 418), (87, .union 3650 107),
  (87, .union 3652 91), (32, .union 3656 55), (80, .union 3664 387), (7, .union 3664 456), (87, .union 3680 109),
  (78, .union 3968 87), (86, .union 3968 110), (27, .union 3968 401), (100, .union 3969 396), (100, .union 3970 404),
  (18, .union 3972 62), (27, .union 3972 3586), (55, .union 3972 3656), (47, .union 3976 401), (53, .union 3976 402),
  (100, .union 3984 417), (46, .union 4000 394), (54, .union 4000 404), (73, .union 4032 93), (27, .union 4032 3586),
  (212, .fixed 7 false), (212, .fixed 11 false), (212, .fixed 13 false), (212, .fixed 14 false), (177, .fixed 15 false),
  (212, .fixed 19 false), (212, .fixed 21 false), (212, .fixed 22 false), (177, .fixed 23 false), (212, .fixed 25 false),
  (212, .fixed 26 false), (177, .fixed 27 false), (212, .fixed 28 false), (177, .fixed 29 false), (177, .fixed 30 false),
  (212, .fixed 35 false), (212, .fixed 37 false), (212, .fixed 38 false), (177, .fixed 39 false), (212, .fixed 41 false),
  (212, .fixed 42 false), (177, .fixed 43 false), (212, .fixed 44 false), (177, .fixed 45 false), (177, .fixed 46 false),
  (212, .fixed 49 false), (212, .fixed 50 false), (177, .fixed 51 false), (212, .fixed 52 false), (177, .fixed 53 false),
  (177, .fixed 54 false), (212, .fixed 56 false), (177, .fixed 57 false), (177, .fixed 58 false), (177, .fixed 60 false),
  (212, .fixed 67 false), (212, .fixed 69 false), (212, .fixed 70 false), (177, .fixed 71 false), (212, .fixed 73 false),
  (212, .fixed 74 false), (177, .fixed 75 false), (212, .fixed 76 false), (177, .fixed 77 false), (177, .fixed 78 false),
  (212, .fixed 81 false), (212, .fixed 82 false), (177, .fixed 83 false), (212, .fixed 84 false), (177, .fixed 85 false),
  (177, .fixed 86 false), (212, .fixed 88 false), (177, .fixed 89 false), (177, .fixed 90 false), (177, .fixed 92 false),
  (212, .fixed 97 false), (212, .fixed 98 false), (177, .fixed 99 false), (212, .fixed 100 false), (177, .fixed 101 false),
  (177, .fixed 102 false), (212, .fixed 104 false), (177, .fixed 105 false), (177, .fixed 106 false), (177, .fixed 108 false),
  (212, .fixed 112 false), (177, .fixed 113 false), (177, .fixed 114 false), (177, .fixed 116 false), (177, .fixed 120 false),
  (278, .fixed 385 false), (278, .fixed 386 false), (278, .fixed 388 false), (211, .fixed 391 false), (278, .fixed 392 false),
  (211, .fixed 395 false), (211, .fixed 397 false), (211, .fixed 398 false), (123, .fixed 399 false), (278, .fixed 400 false),
  (211, .fixed 403 false), (211, .fixed 405 false), (211, .fixed 406 false), (123, .fixed 407 false), (211, .fixed 409 false),
  (211, .fixed 410 false), (123, .fixed 411 false), (211, .fixed 412 false), (123, .fixed 413 false), (123, .fixed 414 false),
  (278, .fixed 416 false), (211, .fixed 419 false), (211, .fixed 421 false), (386, .fixed 422 false), (123, .fixed 423 false),
  (211, .fixed 425 false), (211, .fixed 426 false), (123, .fixed 427 false), (297, .fixed 428 false), (123, .fixed 429 false),
  (123, .fixed 430 false), (211, .fixed 433 false), (211, .fixed 434 false), (123, .fixed 435 false), (211, .fixed 436 false),
  (163, .fixed 437 false), (123, .fixed 438 false), (386, .fixed 440 false), (123, .fixed 441 false), (123, .fixed 442 false),
  (123, .fixed 444 false), (278, .fixed 448 false), (473, .fixed 451 false), (211, .fixed 453 false), (211, .fixed 454 false),
  (123, .fixed 455 false), (211, .fixed 457 false), (211, .fixed 458 false), (123, .fixed 459 false), (439, .fixed 460 false),
  (123, .fixed 461 false), (123, .fixed 462 false), (211, .fixed 465 false), (211, .fixed 466 false), (123, .fixed 467 false),
  (244, .fixed 468 false), (123, .fixed 469 false), (123, .fixed 470 false), (211, .fixed 472 false), (123, .fixed 473 false),
  (123, .fixed 474 false), (123, .fixed 476 false), (211, .fixed 481 false), (211, .fixed 482 false), (123, .fixed 483 false),
  (211, .fixed 484 false), (123, .fixed 485 false), (123, .fixed 486 false), (211, .fixed 488 false), (123, .fixed 489 false),
  (123, .fixed 490 false), (123, .fixed 492 false), (439, .fixed 496 false), (123, .fixed 497 false), (123, .fixed 498 false),
  (123, .fixed 500 false), (123, .fixed 504 false), (199, .fixed 3584 false), (894, .known 4031), (894, .known 4063),
  (894, .known 4079), (894, .known 4087), (894, .known 4091), (894, .known 4093), (894, .known 4094),
  (1200, .known 4095)]

def cardinalityTwelveSevenTiedPairTripleNode6 : ShapeUnsat 12 cardinalityTwelveSevenTiedPairTripleShape cardinalityTwelveSevenTiedPairTripleFix6 :=
  .leaf cardinalityTwelveSevenTiedPairTripleRows6 (lpPass_from_twelveFast cardinalityTwelveSevenTiedPairTripleShape (shapeKnown 12 cardinalityTwelveSevenTiedPairTripleShape) cardinalityTwelveSevenTiedPairTripleFix6
    cardinalityTwelveSevenTiedPairTripleRows6 cardinalityTwelveSevenTiedPairTripleSlots cardinalityTwelveSevenTiedPairTripleSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveSevenTiedPairTripleNode6
end UnionClosedBoundary.FiniteMask
