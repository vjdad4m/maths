import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourShape16 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (6,1)]
private def elevenFourCombo16 : ShapeLPCombo 11 := [
  (1, .score 10),
  (28, .known 2047),
  (17, .known 2046),
  (17, .known 2045),
  (17, .known 2043),
  (17, .known 2039)
]
def elevenFourProof16 : ShapeUnsat 11 elevenFourShape16 [] := .leaf elevenFourCombo16 (by decide +kernel)

def elevenFourShape17 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (7,0)]
private def elevenFourCombo17 : ShapeLPCombo 11 := [
  (1, .score 4),
  (28, .known 2047),
  (17, .known 2046),
  (17, .known 2045),
  (17, .known 2043),
  (17, .known 2039)
]
def elevenFourProof17 : ShapeUnsat 11 elevenFourShape17 [] := .leaf elevenFourCombo17 (by decide +kernel)

def elevenFourShape19 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,0), (2,2)]
private def elevenFourCombo19 : ShapeLPCombo 11 := [
  (117, .union 7 112),
  (17, .union 7 536),
  (57, .union 7 608),
  (75, .union 7 1920),
  (1, .union 19 99),
  (119, .union 19 610),
  (41, .union 19 1029),
  (7, .union 19 1924),
  (1, .union 21 97),
  (105, .union 21 519),
  (48, .union 21 1027),
  (13, .union 21 1052),
  (1, .union 22 98),
  (19, .union 22 515),
  (35, .union 22 1031),
  (13, .union 22 1050),
  (90, .union 22 1120),
  (10, .union 22 1121),
  (26, .union 23 97),
  (60, .union 23 1121),
  (22, .union 23 1125),
  (22, .union 25 611),
  (157, .union 25 1030),
  (13, .union 25 1042),
  (46, .union 25 1920),
  (141, .union 26 517),
  (13, .union 26 518),
  (5, .union 26 612),
  (79, .union 26 1920),
  (121, .union 27 102),
  (12, .union 27 112),
  (13, .union 27 530),
  (53, .union 27 1922),
  (12, .union 28 98),
  (13, .union 28 517),
  (6, .union 28 1121),
  (119, .union 28 1122),
  (88, .union 28 1124),
  (12, .union 29 97),
  (119, .union 29 609),
  (67, .union 29 1922),
  (120, .union 30 608),
  (79, .union 30 1120),
  (84, .union 97 1044),
  (61, .union 97 1048),
  (77, .union 97 1052),
  (30, .union 98 538),
  (98, .union 98 1538),
  (120, .union 98 1921),
  (138, .union 99 536),
  (24, .union 99 1030),
  (64, .union 99 1042),
  (25, .union 100 530),
  (42, .union 100 1041),
  (80, .union 100 1048),
  (113, .union 100 1924),
  (31, .union 101 1027),
  (98, .union 101 1537),
  (98, .union 101 1540),
  (45, .union 102 530),
  (61, .union 102 1029),
  (53, .union 103 120),
  (59, .union 103 518),
  (41, .union 103 1041),
  (33, .union 112 538),
  (21, .union 114 519),
  (80, .union 114 1029),
  (73, .union 116 515),
  (28, .union 116 517),
  (90, .union 120 515),
  (27, .union 120 538),
  (13, .union 120 1048),
  (8, .union 120 1120),
  (78, .union 121 612),
  (32, .union 121 1124),
  (67, .union 518 1027),
  (43, .union 518 1121),
  (6, .union 529 1042),
  (77, .union 529 1050),
  (91, .union 537 1031),
  (36, .union 612 1027),
  (10, .score 0),
  (10, .score 1),
  (10, .score 2),
  (24, .score 4),
  (21, .score 5),
  (22, .score 9),
  (22, .score 10),
  (1312, .known 2047),
  (981, .known 2046),
  (981, .known 2045),
  (981, .known 2043),
  (1193, .known 2039)
]
private def elevenFourMask19 : ℕ := 32316514871651511394307025436404390755671730942130126764222421560253768117789997806758886582004437373692281044173578015794114381721630093990117859164925909549536062773833038037351497259396813366898952601606181475350552040203120607915773654363975680676358835031127178777912920743513068458808755912532165451261517264136301967463750536029848388048857049041643475034805362827684815267014994698445034750109748065000428832002661557256345867439259645908077088490282519558957098111181457778784183679046086685266242900560028841767651743994591382222174106715876550518488035846310244373495186201750062525776871548676792604164225
private theorem elevenFourMask19_checked : binaryLPSlots 11 elevenFourShape19 elevenFourMask19 := by decide +kernel
def elevenFourProof19 : ShapeUnsat 11 elevenFourShape19 [] := .leaf elevenFourCombo19 (lpPass_from_binaryGeneric elevenFourShape19 (shapeKnown 11 elevenFourShape19) [] elevenFourCombo19 elevenFourMask19 elevenFourMask19_checked (by decide +kernel) (by decide +kernel))

def elevenFourShape20 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,0), (3,1)]
private def elevenFourCombo20 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (6, .score 4),
  (4, .score 5),
  (6, .score 10),
  (237, .known 2047),
  (175, .known 2046),
  (175, .known 2045),
  (175, .known 2043),
  (215, .known 2039)
]
def elevenFourProof20 : ShapeUnsat 11 elevenFourShape20 [] := .leaf elevenFourCombo20 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
