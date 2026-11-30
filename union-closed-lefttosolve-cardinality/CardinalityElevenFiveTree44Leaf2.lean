import CardinalityElevenFiveTree44Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree44Combo2 : ShapeLPCombo 11 := [
  (8, .score 0), (25, .score 2), (18, .score 4), (18, .score 6), (15, .score 8),
  (11, .score 9), (4, .score 10), (37, .union 101 29), (96, .union 261 22), (37, .union 261 23),
  (133, .union 261 25), (109, .union 261 30), (34, .union 261 31), (96, .union 261 70), (37, .union 261 71),
  (89, .union 261 81), (146, .union 261 88), (100, .union 261 89), (133, .union 261 97), (109, .union 261 102),
  (34, .union 261 103), (146, .union 261 112), (100, .union 261 113), (173, .union 261 120), (111, .union 261 121),
  (99, .union 273 261), (23, .union 280 7), (99, .union 321 261), (11, .union 321 273), (23, .union 352 7),
  (44, .union 352 262), (47, .union 352 281), (32, .union 518 69), (17, .union 518 280), (21, .union 519 97),
  (138, .union 529 261), (195, .union 536 261), (15, .union 537 261), (138, .union 577 261), (19, .union 600 517),
  (195, .union 608 261), (93, .union 609 261), (37, .union 609 281), (78, .union 632 261), (68, .union 769 592),
  (39, .union 772 28), (89, .union 784 261), (28, .union 785 261), (100, .union 792 261), (23, .union 793 7),
  (89, .union 832 261), (28, .union 833 261), (57, .union 864 28), (23, .union 865 261), (14, .union 1029 368),
  (33, .union 1029 609), (114, .union 1030 280), (31, .union 1030 281), (38, .union 1030 336), (5, .union 1031 540),
  (62, .union 1041 261), (11, .union 1041 1030), (7, .union 1044 769), (44, .union 1044 864), (38, .union 1046 352),
  (23, .union 1048 7), (219, .union 1048 261), (128, .union 1049 353), (53, .union 1049 517), (11, .union 1049 1029),
  (77, .union 1054 261), (40, .union 1089 21), (50, .union 1089 261), (13, .union 1089 280), (49, .union 1104 769),
  (68, .union 1104 1029), (63, .union 1105 261), (66, .union 1113 261), (196, .union 1120 261), (36, .union 1120 769),
  (23, .union 1121 7), (79, .union 1121 519), (95, .union 1121 537), (11, .union 1121 1029), (19, .union 1121 1052),
  (32, .union 1124 537), (77, .union 1126 261), (32, .union 1136 1031), (66, .union 1137 261), (155, .union 1144 261),
  (23, .union 1281 368), (72, .union 1281 1094), (114, .union 1281 1112), (9, .union 1284 582), (80, .union 1284 1136),
  (27, .union 1285 600), (11, .union 1286 518), (22, .union 1286 537), (35, .union 1286 1089), (2, .union 1287 1048),
  (8, .union 1287 1049), (12, .union 1287 1120), (116, .union 1296 261), (10, .union 1297 7), (14, .union 1297 1089),
  (67, .union 1297 1092), (64, .union 1304 263), (17, .union 1304 517), (16, .union 1304 1044), (85, .union 1305 518),
  (127, .union 1344 261), (11, .union 1344 1136), (37, .union 1345 774), (32, .union 1345 1286), (74, .union 1376 262),
  (4, .union 1376 540), (18, .union 1376 580), (27, .union 1376 1049), (41, .union 1376 1124), (43, .union 1377 7),
  (23, .union 1377 261), (100, .union 1537 261), (18, .union 1537 532), (9, .union 1537 612), (34, .union 1537 1046),
  (54, .union 1537 1052), (22, .union 1537 1112), (63, .union 1540 97), (54, .union 1540 1041), (60, .union 1541 25),
  (2, .union 1541 336), (1, .union 1541 1305), (122, .union 1542 261), (14, .union 1542 1305), (5, .union 1543 261),
  (61, .union 1543 1041), (166, .union 1552 261), (127, .union 1553 261), (199, .union 1560 261), (144, .union 1561 261),
  (166, .union 1600 261), (127, .union 1601 261), (199, .union 1632 261), (144, .union 1633 261), (23, .union 1792 25),
  (78, .union 1792 100), (37, .union 1792 344), (27, .union 1792 600), (22, .union 1792 1345), (7, .union 1793 69),
  (18, .union 1793 100), (12, .union 1793 281), (9, .union 1793 534), (73, .union 1793 624), (13, .union 1793 1136),
  (22, .union 1793 1296), (63, .union 1808 261), (66, .union 1816 261), (63, .union 1856 261), (66, .union 1888 261),
  (127, .union 1920 1031), (66, .union 1920 1304), (34, .union 1920 1377), (127, .union 1921 261), (15, .union 1921 352),
  (36, .union 1921 1089), (66, .union 1936 261), (136, .union 1944 261), (66, .union 1984 261), (69, .union 2016 261),
  (1100, .known 2047), (830, .known 2046), (1000, .known 2045), (1000, .known 2039), (1000, .known 2015),
  (1000, .known 1919), (6552, .fixed 261 true)]

def fiveTree44Node2 : ShapeUnsat 11 fiveTree44Shape fiveTree44Fix2 :=
  .leaf fiveTree44Combo2 (lpPass_from_binaryGeneric fiveTree44Shape (shapeKnown 11 fiveTree44Shape) fiveTree44Fix2
    fiveTree44Combo2 fiveTree44Slots fiveTree44Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree44Node2

end UnionClosedBoundary.FiniteMask
