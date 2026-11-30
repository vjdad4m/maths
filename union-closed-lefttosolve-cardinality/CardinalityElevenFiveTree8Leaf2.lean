import CardinalityElevenFiveTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree8Combo2 : ShapeLPCombo 11 := [
  (18, .score 0), (18, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (18, .score 8), (9, .score 9), (10, .score 10), (91, .union 30 25), (150, .union 259 13),
  (150, .union 259 21), (44, .union 259 26), (218, .union 259 28), (100, .union 259 29), (59, .union 261 25),
  (9, .union 262 30), (35, .union 268 259), (13, .union 270 259), (48, .union 276 259), (8, .union 276 265),
  (65, .union 276 266), (150, .union 280 259), (4, .union 281 259), (46, .union 284 259), (25, .union 284 273),
  (17, .union 284 274), (92, .union 517 268), (57, .union 517 273), (38, .union 518 259), (17, .union 518 274),
  (149, .union 521 259), (49, .union 522 259), (70, .union 522 262), (217, .union 524 259), (77, .union 526 259),
  (112, .union 529 259), (25, .union 529 265), (13, .union 529 277), (87, .union 530 259), (4, .union 530 282),
  (12, .union 531 284), (217, .union 532 259), (77, .union 533 259), (12, .union 534 523), (217, .union 536 259),
  (91, .union 537 259), (8, .union 537 281), (49, .union 538 11), (23, .union 538 261), (187, .union 540 259),
  (75, .union 769 259), (59, .union 770 22), (149, .union 772 259), (12, .union 773 259), (62, .union 776 22),
  (5, .union 776 278), (10, .union 776 538), (12, .union 777 534), (12, .union 778 23), (4, .union 780 27),
  (62, .union 780 259), (22, .union 780 526), (146, .union 784 14), (3, .union 784 262), (12, .union 786 534),
  (62, .union 788 259), (15, .union 788 265), (22, .union 788 533), (48, .union 792 259), (14, .union 1027 259),
  (58, .union 1027 530), (56, .union 1029 19), (85, .union 1029 259), (128, .union 1030 259), (12, .union 1030 774),
  (1, .union 1031 14), (13, .union 1033 269), (29, .union 1033 276), (52, .union 1033 515), (93, .union 1034 259),
  (47, .union 1034 274), (1, .union 1035 772), (195, .union 1036 259), (13, .union 1036 792), (26, .union 1037 19),
  (57, .union 1037 259), (88, .union 1038 259), (28, .union 1041 22), (106, .union 1041 26), (6, .union 1041 769),
  (111, .union 1042 259), (29, .union 1042 515), (1, .union 1043 515), (208, .union 1044 259), (88, .union 1045 259),
  (17, .union 1046 525), (208, .union 1048 259), (88, .union 1049 259), (12, .union 1050 785), (38, .union 1050 792),
  (5, .union 1050 1037), (175, .union 1052 259), (72, .union 1281 776), (72, .union 1282 259), (94, .union 1284 518),
  (46, .union 1284 1033), (1, .union 1285 1050), (1, .union 1286 780), (120, .union 1288 259), (20, .union 1288 534),
  (1, .union 1289 517), (1, .union 1290 522), (33, .union 1292 259), (12, .union 1292 519), (17, .union 1292 538),
  (101, .union 1296 259), (17, .union 1296 266), (22, .union 1296 770), (1, .union 1297 525), (1, .union 1298 1048),
  (77, .union 1300 259), (10, .union 1300 780), (3, .union 1304 14), (7, .union 1304 15), (78, .union 1304 259),
  (82, .union 1537 7), (32, .union 1537 11), (26, .union 1537 1292), (140, .union 1538 259), (208, .union 1540 259),
  (9, .union 1541 27), (8, .union 1541 282), (70, .union 1541 1046), (87, .union 1542 259), (208, .union 1544 259),
  (23, .union 1545 268), (22, .union 1545 522), (42, .union 1545 534), (87, .union 1546 259), (175, .union 1548 259),
  (208, .union 1552 259), (87, .union 1553 259), (6, .union 1554 15), (81, .union 1554 525), (175, .union 1556 259),
  (175, .union 1560 259), (74, .union 1792 259), (34, .union 1792 265), (32, .union 1792 1050), (79, .union 1796 259),
  (7, .union 1796 287), (1, .union 1796 518), (1, .union 1800 23), (79, .union 1800 259), (8, .union 1800 522),
  (79, .union 1808 259), (8, .union 1808 278), (217, .union 2016 259), (140, .union 2017 259), (112, .union 2020 259),
  (112, .union 2024 259), (112, .union 2032 259), (1100, .known 2047), (614, .known 2046), (614, .known 2045),
  (818, .known 2043), (818, .known 2039), (818, .known 2031), (7442, .fixed 259 true)]

def fiveTree8Node2 : ShapeUnsat 11 fiveTree8Shape fiveTree8Fix2 :=
  .leaf fiveTree8Combo2 (lpPass_from_binaryGeneric fiveTree8Shape (shapeKnown 11 fiveTree8Shape) fiveTree8Fix2
    fiveTree8Combo2 fiveTree8Slots fiveTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree8Node2

end UnionClosedBoundary.FiniteMask
