import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Combo5 : ShapeLPCombo 11 := [
  (83, .score 0), (83, .score 1), (83, .score 2), (194, .score 4), (139, .score 6),
  (139, .score 7), (139, .score 9), (139, .score 10), (83, .union 91 31), (500, .union 93 31),
  (1250, .union 135 89), (250, .union 135 92), (417, .union 149 90), (750, .union 195 156), (167, .union 198 27),
  (694, .union 208 7), (1306, .union 224 19), (750, .union 224 21), (1333, .union 225 30), (417, .union 225 92),
  (778, .union 226 153), (806, .union 227 90), (250, .union 228 154), (806, .union 248 23), (167, .union 519 26),
  (139, .union 519 231), (500, .union 531 156), (250, .union 537 86), (83, .union 542 149), (1000, .union 579 540),
  (611, .union 581 538), (417, .union 582 198), (250, .union 582 537), (194, .union 583 28), (694, .union 592 21),
  (1000, .union 643 28), (1000, .union 646 27), (694, .union 656 22), (250, .union 664 31), (778, .union 704 22),
  (306, .union 704 26), (417, .union 705 30), (583, .union 736 197), (28, .union 737 90), (472, .union 737 158),
  (417, .union 738 198), (333, .union 740 519), (750, .union 1031 537), (250, .union 1043 540), (250, .union 1043 581),
  (417, .union 1045 542), (83, .union 1045 705), (83, .union 1049 582), (500, .union 1049 645), (528, .union 1049 736),
  (417, .union 1051 91), (83, .union 1051 539), (333, .union 1053 519), (167, .union 1054 1053), (500, .union 1091 26),
  (389, .union 1091 28), (250, .union 1093 216), (750, .union 1093 1050), (500, .union 1094 533), (500, .union 1094 645),
  (194, .union 1095 199), (500, .union 1112 147), (167, .union 1112 157), (500, .union 1155 708), (83, .union 1157 27),
  (83, .union 1157 92), (333, .union 1157 1054), (417, .union 1158 539), (500, .union 1158 541), (83, .union 1158 1112),
  (694, .union 1168 7), (167, .union 1176 31), (500, .union 1176 83), (83, .union 1176 738), (167, .union 1216 19),
  (750, .union 1216 25), (500, .union 1217 1052), (500, .union 1218 1052), (500, .union 1220 534), (500, .union 1248 1050),
  (250, .union 1248 1052), (500, .union 1248 1155), (500, .union 1250 1157), (139, .union 1252 28), (167, .union 1252 94),
  (1000, .union 1539 229), (28, .union 1541 21), (972, .union 1541 226), (306, .union 1542 227), (556, .union 1542 600),
  (139, .union 1542 736), (194, .union 1543 1159), (111, .union 1552 26), (111, .union 1552 28), (167, .union 1552 740),
  (111, .union 1552 1049), (194, .union 1552 1104), (750, .union 1560 1031), (861, .union 1600 7), (222, .union 1600 25),
  (500, .union 1601 664), (500, .union 1602 92), (500, .union 1604 216), (1083, .union 1664 25), (500, .union 1665 154),
  (500, .union 1668 154), (333, .union 1792 94), (500, .union 1792 155), (333, .union 1792 157), (194, .union 1792 647),
  (500, .union 1792 1046), (194, .union 1792 1252), (1222, .union 1793 71), (500, .union 1793 85), (28, .union 1793 158),
  (389, .union 1794 228), (1111, .union 1794 230), (56, .union 1794 240), (194, .union 1794 600), (1111, .union 1795 228),
  (222, .union 1796 28), (1528, .union 1796 29), (111, .union 1797 538), (500, .union 1797 706), (500, .union 1797 1666),
  (972, .union 1798 26), (28, .union 1798 1049), (111, .union 1798 1091), (139, .union 1799 581), (500, .union 1808 150),
  (250, .union 1808 582), (111, .union 1816 31), (694, .union 1816 240), (528, .union 1856 519), (500, .union 1856 1249),
  (222, .union 1857 29), (208, .union 1857 538), (500, .union 1858 1104), (194, .union 1860 23), (139, .union 1860 27),
  (167, .union 1860 1216), (361, .union 1920 27), (472, .union 1920 153), (417, .union 1920 197), (278, .union 1921 71),
  (222, .union 1921 1856), (250, .union 1922 86), (250, .union 1922 195), (111, .union 1924 229), (319, .union 1924 538),
  (69, .union 1924 1857), (11000, .known 2047), (8250, .known 2046), (8250, .known 2045), (8250, .known 2043),
  (10000, .known 2039), (10000, .known 2015), (10000, .known 1791), (1861, .fixed 67 false), (1861, .fixed 69 false),
  (1861, .fixed 70 false), (1861, .fixed 131 false), (1861, .fixed 133 false), (1861, .fixed 134 false), (1861, .fixed 515 false),
  (1861, .fixed 517 false), (1861, .fixed 518 false), (1861, .fixed 1027 false), (1861, .fixed 1029 false), (1861, .fixed 1030 false),
  (1083, .fixed 81 false), (1083, .fixed 82 false), (1083, .fixed 84 false), (1083, .fixed 145 false), (1083, .fixed 146 false),
  (1083, .fixed 148 false), (1083, .fixed 529 false), (1083, .fixed 530 false), (1083, .fixed 532 false), (1083, .fixed 1041 false),
  (1083, .fixed 1042 false), (1083, .fixed 1044 false), (1472, .fixed 577 false), (1472, .fixed 578 false), (1472, .fixed 580 false),
  (1472, .fixed 641 false), (1472, .fixed 642 false), (1472, .fixed 644 false), (1472, .fixed 1089 false), (1472, .fixed 1090 false),
  (1472, .fixed 1092 false), (1472, .fixed 1153 false), (1472, .fixed 1154 false), (1472, .fixed 1156 false), (1472, .fixed 193 false),
  (1472, .fixed 194 false), (1472, .fixed 196 false), (1472, .fixed 1537 false), (1472, .fixed 1538 false), (1472, .fixed 1540 false),
  (1667, .fixed 88 false), (1667, .fixed 152 false), (1667, .fixed 536 false), (1667, .fixed 1048 false)]

def sixTree21Node5 : ShapeUnsat 11 sixTree21Shape sixTree21Fix5 :=
  .leaf sixTree21Combo5 (lpPass_from_elevenFast sixTree21Shape (shapeKnown 11 sixTree21Shape) sixTree21Fix5
    sixTree21Combo5 sixTree21Slots sixTree21Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree21Node5

end UnionClosedBoundary.FiniteMask
