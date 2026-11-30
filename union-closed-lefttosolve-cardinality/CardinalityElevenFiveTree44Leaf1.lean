import CardinalityElevenFiveTree44Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree44Combo1 : ShapeLPCombo 11 := [
  (22, .score 2), (22, .score 4), (22, .score 6), (11, .score 8), (11, .score 9),
  (11, .score 10), (50, .union 113 30), (11, .union 262 102), (100, .union 263 89), (22, .union 263 103),
  (11, .union 263 120), (67, .union 263 121), (22, .union 280 97), (100, .union 281 101), (86, .union 281 103),
  (11, .union 324 97), (22, .union 518 97), (44, .union 518 280), (67, .union 518 352), (11, .union 518 353),
  (50, .union 519 113), (11, .union 536 81), (22, .union 536 97), (17, .union 769 30), (72, .union 769 31),
  (89, .union 769 112), (11, .union 769 580), (67, .union 772 536), (56, .union 774 537), (56, .union 784 262),
  (89, .union 792 102), (50, .union 793 519), (6, .union 793 775), (89, .union 832 25), (22, .union 833 29),
  (33, .union 833 30), (22, .union 833 784), (22, .union 865 25), (44, .union 865 774), (22, .union 1030 25),
  (22, .union 1030 97), (100, .union 1030 280), (11, .union 1030 772), (144, .union 1048 608), (22, .union 1048 769),
  (189, .union 1049 353), (11, .union 1092 772), (11, .union 1104 352), (22, .union 1120 25), (100, .union 1120 262),
  (22, .union 1120 536), (22, .union 1120 769), (56, .union 1121 793), (58, .union 1281 22), (58, .union 1281 23),
  (39, .union 1281 31), (11, .union 1281 336), (22, .union 1281 518), (11, .union 1281 532), (11, .union 1281 592),
  (11, .union 1281 784), (11, .union 1281 1044), (89, .union 1284 352), (78, .union 1285 609), (100, .union 1286 785),
  (11, .union 1287 276), (100, .union 1287 1121), (89, .union 1296 97), (100, .union 1297 775), (89, .union 1304 1031),
  (11, .union 1304 1121), (44, .union 1305 865), (78, .union 1344 7), (11, .union 1344 769), (100, .union 1345 519),
  (100, .union 1376 1031), (111, .union 1377 537), (89, .union 1537 28), (89, .union 1537 69), (67, .union 1537 100),
  (56, .union 1540 97), (22, .union 1540 536), (11, .union 1540 1281), (100, .union 1541 864), (53, .union 1542 609),
  (11, .union 1543 792), (89, .union 1552 7), (89, .union 1553 120), (11, .union 1553 1031), (100, .union 1560 773),
  (69, .union 1561 609), (6, .union 1561 775), (36, .union 1561 1542), (89, .union 1600 25), (3, .union 1601 103),
  (31, .union 1601 121), (67, .union 1601 1305), (44, .union 1632 7), (42, .union 1632 23), (14, .union 1632 281),
  (11, .union 1633 1049), (100, .union 1633 1543), (89, .union 1792 21), (78, .union 1792 88), (78, .union 1793 29),
  (100, .union 1793 71), (22, .union 1793 100), (31, .union 1920 22), (14, .union 1920 121), (22, .union 1920 536),
  (33, .union 1920 537), (22, .union 1920 608), (11, .union 1920 1030), (33, .union 1920 1121), (22, .union 1920 1285),
  (11, .union 1920 1542), (33, .union 1921 7), (89, .union 1921 70), (78, .union 1921 81), (11, .union 1921 88),
  (22, .union 1921 833), (1100, .known 2047), (1000, .known 2046), (1000, .known 2045), (1000, .known 2039),
  (1000, .known 2015), (1000, .known 1919), (167, .fixed 261 false), (167, .fixed 273 false), (167, .fixed 321 false),
  (167, .fixed 517 false), (167, .fixed 529 false), (167, .fixed 577 false), (167, .fixed 1029 false), (167, .fixed 1041 false),
  (167, .fixed 1089 false)]

def fiveTree44Node1 : ShapeUnsat 11 fiveTree44Shape fiveTree44Fix1 :=
  .leaf fiveTree44Combo1 (lpPass_from_binaryGeneric fiveTree44Shape (shapeKnown 11 fiveTree44Shape) fiveTree44Fix1
    fiveTree44Combo1 fiveTree44Slots fiveTree44Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree44Node1

end UnionClosedBoundary.FiniteMask
