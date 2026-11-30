import CardinalityElevenSevenTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree1Combo6 : ShapeLPCombo 11 := [
  (9, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (8, .score 5), (8, .score 6), (22, .score 9), (22, .score 10), (26, .union 102 61),
  (10, .union 103 27), (4, .union 103 29), (5, .union 519 111), (74, .union 519 125), (25, .union 523 47),
  (29, .union 523 71), (80, .union 525 71), (18, .union 526 111), (73, .union 526 124), (74, .union 531 63),
  (7, .union 531 111), (75, .union 533 95), (6, .union 533 111), (23, .union 537 59), (50, .union 537 107),
  (81, .union 540 59), (3, .union 549 115), (76, .union 549 117), (1, .union 550 39), (70, .union 553 101),
  (90, .union 556 102), (27, .union 561 102), (51, .union 561 124), (17, .union 564 102), (73, .union 564 115),
  (91, .union 568 47), (1, .union 572 553), (40, .union 585 47), (41, .union 585 109), (74, .union 588 121),
  (4, .union 588 124), (1, .union 589 561), (6, .union 593 71), (59, .union 593 109), (51, .union 596 103),
  (2, .union 597 553), (92, .union 600 71), (63, .union 609 61), (6, .union 609 596), (16, .union 612 593),
  (13, .union 614 27), (14, .union 620 572), (1, .union 625 588), (4, .union 1046 113), (5, .union 1046 612),
  (46, .union 1066 109), (42, .union 1066 124), (1, .union 1066 628), (27, .union 1068 594), (64, .union 1073 77),
  (15, .union 1073 604), (55, .union 1074 77), (35, .union 1074 596), (15, .union 1076 542), (12, .union 1076 581),
  (50, .union 1076 594), (14, .union 1076 632), (13, .union 1078 628), (28, .union 1080 102), (61, .union 1080 550),
  (1, .union 1080 598), (14, .union 1084 588), (79, .union 1091 115), (1, .union 1093 527), (1, .union 1093 569),
  (1, .union 1093 587), (15, .union 1093 602), (63, .union 1093 1068), (51, .union 1094 23), (13, .union 1094 558),
  (14, .union 1094 566), (13, .union 1094 618), (51, .union 1097 59), (28, .union 1097 102), (1, .union 1097 1061),
  (1, .union 1098 535), (7, .union 1098 553), (69, .union 1098 581), (14, .union 1098 626), (91, .union 1100 103),
  (1, .union 1101 540), (14, .union 1102 594), (80, .union 1105 117), (67, .union 1106 61), (10, .union 1106 109),
  (10, .union 1106 540), (1, .union 1107 539), (83, .union 1108 121), (8, .union 1108 537), (1, .union 1108 583),
  (1, .union 1109 594), (14, .union 1110 598), (14, .union 1112 570), (78, .union 1112 1061), (1, .union 1113 595),
  (2, .union 1114 541), (2, .union 1114 601), (10, .union 1114 609), (1, .union 1116 539), (14, .union 1116 590),
  (79, .union 1121 107), (89, .union 1122 77), (1, .union 1124 101), (90, .union 1128 113), (207, .union 1537 15),
  (157, .union 1537 23), (112, .union 1537 27), (201, .union 1537 29), (219, .union 1537 30), (157, .union 1537 31),
  (198, .union 1537 39), (206, .union 1537 43), (207, .union 1537 45), (217, .union 1537 46), (207, .union 1537 51),
  (207, .union 1537 53), (218, .union 1537 54), (156, .union 1537 55), (207, .union 1537 57), (218, .union 1537 58),
  (218, .union 1537 60), (169, .union 1537 62), (207, .union 1537 75), (218, .union 1537 78), (157, .union 1537 79),
  (208, .union 1537 83), (208, .union 1537 85), (219, .union 1537 86), (157, .union 1537 87), (208, .union 1537 89),
  (219, .union 1537 90), (157, .union 1537 91), (219, .union 1537 92), (158, .union 1537 93), (171, .union 1537 94),
  (206, .union 1537 99), (136, .union 1537 101), (207, .union 1537 105), (217, .union 1537 106), (218, .union 1537 108),
  (169, .union 1537 110), (114, .union 1537 113), (218, .union 1537 114), (218, .union 1537 116), (169, .union 1537 118),
  (74, .union 1537 119), (218, .union 1537 120), (169, .union 1537 122), (74, .union 1537 123), (90, .union 1537 126),
  (91, .union 1537 534), (91, .union 1537 538), (79, .union 1537 547), (28, .union 1537 550), (90, .union 1537 554),
  (89, .union 1537 562), (80, .union 1537 579), (91, .union 1537 582), (87, .union 1537 586), (90, .union 1537 610),
  (70, .union 1537 612), (89, .union 1537 616), (91, .union 1537 624), (79, .union 1537 1031), (79, .union 1537 1035),
  (80, .union 1537 1037), (87, .union 1537 1038), (80, .union 1537 1043), (80, .union 1537 1045), (46, .union 1537 1046),
  (80, .union 1537 1049), (91, .union 1537 1050), (91, .union 1537 1052), (1, .union 1537 1053), (78, .union 1537 1059),
  (70, .union 1537 1062), (79, .union 1537 1065), (89, .union 1537 1124), (90, .union 1537 1136), (4, .union 1538 29),
  (3, .union 1538 1038), (2, .union 1540 562), (3, .union 1540 586), (2, .union 1544 616), (19, .union 1544 1062),
  (8, .union 1552 39), (36, .union 1568 1046), (37, .union 1600 111), (74, .union 1920 27), (26, .union 1920 523),
  (4, .union 1920 1106), (16, .union 1921 1544), (29, .union 1922 1537), (30, .union 1924 1552), (27, .union 1928 107),
  (3, .union 1928 1540), (31, .union 1936 1537), (29, .union 1952 1540), (30, .union 1984 1538), (1100, .known 2047),
  (810, .known 2046), (835, .known 2045), (836, .known 2043), (836, .known 2039), (837, .known 2031),
  (834, .known 2015), (836, .known 1983), (128, .fixed 515 false), (128, .fixed 517 false), (136, .fixed 518 false),
  (128, .fixed 521 false), (136, .fixed 522 false), (137, .fixed 524 false), (129, .fixed 529 false), (137, .fixed 530 false),
  (137, .fixed 532 false), (137, .fixed 536 false), (127, .fixed 545 false), (136, .fixed 546 false), (136, .fixed 548 false),
  (136, .fixed 552 false), (136, .fixed 560 false), (128, .fixed 577 false), (136, .fixed 578 false), (137, .fixed 580 false),
  (137, .fixed 584 false), (137, .fixed 592 false), (136, .fixed 608 false), (127, .fixed 1027 false), (128, .fixed 1029 false),
  (136, .fixed 1030 false), (128, .fixed 1033 false), (136, .fixed 1034 false), (136, .fixed 1036 false), (128, .fixed 1041 false),
  (136, .fixed 1042 false), (137, .fixed 1044 false), (137, .fixed 1048 false), (127, .fixed 1057 false), (135, .fixed 1058 false),
  (136, .fixed 1060 false), (136, .fixed 1064 false), (136, .fixed 1072 false), (128, .fixed 1089 false), (136, .fixed 1090 false),
  (136, .fixed 1092 false), (136, .fixed 1096 false), (137, .fixed 1104 false), (136, .fixed 1120 false), (227, .fixed 7 false),
  (227, .fixed 11 false), (227, .fixed 13 false), (236, .fixed 14 false), (227, .fixed 19 false), (228, .fixed 21 false),
  (236, .fixed 22 false), (228, .fixed 25 false), (236, .fixed 26 false), (236, .fixed 28 false), (226, .fixed 35 false),
  (227, .fixed 37 false), (235, .fixed 38 false), (227, .fixed 41 false), (235, .fixed 42 false), (235, .fixed 44 false),
  (227, .fixed 49 false), (235, .fixed 50 false), (236, .fixed 52 false), (236, .fixed 56 false), (227, .fixed 67 false),
  (227, .fixed 69 false), (236, .fixed 70 false), (227, .fixed 73 false), (236, .fixed 74 false), (236, .fixed 76 false),
  (228, .fixed 81 false), (236, .fixed 82 false), (236, .fixed 84 false), (236, .fixed 88 false), (227, .fixed 97 false),
  (235, .fixed 98 false), (235, .fixed 100 false), (235, .fixed 104 false), (236, .fixed 112 false), (10789, .fixed 1537 true)]

def sevenTree1Node6 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix6 :=
  .leaf sevenTree1Combo6 (lpPass_from_elevenFast sevenTree1Shape (shapeKnown 11 sevenTree1Shape) sevenTree1Fix6
    sevenTree1Combo6 sevenTree1Slots sevenTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree1Node6

end UnionClosedBoundary.FiniteMask
