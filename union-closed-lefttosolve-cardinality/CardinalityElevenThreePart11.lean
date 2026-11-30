import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape49 : OmissionShape := [(1,0), (1,0), (1,1), (6,1)]
private def elevenThreeCombo49 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 10),
  (27, .known 2047),
  (23, .known 2046),
  (23, .known 2045),
  (25, .known 2043)
]
def elevenThreeProof49 : ShapeUnsat 11 elevenThreeShape49 [] := .leaf elevenThreeCombo49 (by decide +kernel)

def elevenThreeShape50 : OmissionShape := [(1,0), (1,0), (1,1), (7,0)]
private def elevenThreeCombo50 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (26, .known 2047),
  (24, .known 2046),
  (24, .known 2045),
  (24, .known 2043)
]
def elevenThreeProof50 : ShapeUnsat 11 elevenThreeShape50 [] := .leaf elevenThreeCombo50 (by decide +kernel)

def elevenThreeShape52 : OmissionShape := [(1,0), (1,0), (1,2), (2,0), (2,2)]
private def elevenThreeCombo52 : ShapeLPCombo 11 := [
  (165, .union 11 609),
  (135, .union 11 1921),
  (39, .union 19 104),
  (120, .union 19 1033),
  (1, .union 19 1121),
  (13, .union 19 1136),
  (128, .union 19 1922),
  (134, .union 25 99),
  (30, .union 25 105),
  (61, .union 26 98),
  (111, .union 26 608),
  (44, .union 28 610),
  (167, .union 28 1120),
  (51, .union 29 97),
  (19, .union 29 529),
  (47, .union 29 531),
  (73, .union 29 1537),
  (85, .union 30 98),
  (43, .union 30 522),
  (73, .union 30 1027),
  (12, .union 31 106),
  (58, .union 31 1042),
  (86, .union 31 1122),
  (90, .union 97 521),
  (89, .union 97 1034),
  (74, .union 97 1041),
  (26, .union 97 1544),
  (61, .union 98 1042),
  (130, .union 98 1920),
  (28, .union 99 530),
  (3, .union 99 1043),
  (35, .union 99 1048),
  (66, .union 99 1921),
  (86, .union 99 1922),
  (162, .union 104 1538),
  (13, .union 105 120),
  (26, .union 105 515),
  (35, .union 105 1043),
  (74, .union 105 1121),
  (77, .union 106 610),
  (61, .union 106 1034),
  (38, .union 106 1123),
  (115, .union 112 1035),
  (86, .union 112 1920),
  (88, .union 113 522),
  (90, .union 113 529),
  (38, .union 114 515),
  (25, .union 114 530),
  (125, .union 114 611),
  (90, .union 515 1041),
  (34, .union 515 1120),
  (102, .union 515 1122),
  (64, .union 521 530),
  (31, .union 522 531),
  (128, .union 523 1027),
  (45, .union 529 1027),
  (44, .union 530 1033),
  (1, .union 530 1537),
  (50, .union 531 1121),
  (26, .union 536 1035),
  (80, .union 608 1537),
  (55, .union 610 1027),
  (22, .union 1034 1920),
  (53, .union 1042 1121),
  (102, .union 1043 1123),
  (7, .score 0),
  (6, .score 1),
  (25, .score 3),
  (25, .score 4),
  (26, .score 5),
  (26, .score 9),
  (25, .score 10),
  (1544, .known 2047),
  (1263, .known 2046),
  (1287, .known 2045),
  (1404, .known 2043)
]
private def elevenThreeMask52 : ℕ := 32198193548547399813606404086543752200263717007280385162242598943059123477264252907521366779854193660186093856545533541945627041919735241659430086084244154680070176741415288042842076391288047950937721757718294115564978254264953920133708186219597430029203175873455740294819857069850517107152977218927913848217604324473551057598843842758966137700585370577834792435416972759946645110218708345669949719185773461467258381430721532734997976554819393175369484626690785282338280044367136866275063127885556304776880995366653826293953120471649817446553639506156508617544890514709574888786777430980682008906034694970611444746241
private theorem elevenThreeMask52_checked : binaryLPSlots 11 elevenThreeShape52 elevenThreeMask52 := by decide +kernel
def elevenThreeProof52 : ShapeUnsat 11 elevenThreeShape52 [] := .leaf elevenThreeCombo52 (lpPass_from_binaryGeneric elevenThreeShape52 (shapeKnown 11 elevenThreeShape52) [] elevenThreeCombo52 elevenThreeMask52 elevenThreeMask52_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape53 : OmissionShape := [(1,0), (1,0), (1,2), (2,0), (3,1)]
private def elevenThreeCombo53 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (7, .score 10),
  (287, .known 2047),
  (213, .known 2046),
  (213, .known 2045),
  (261, .known 2043)
]
def elevenThreeProof53 : ShapeUnsat 11 elevenThreeShape53 [] := .leaf elevenThreeCombo53 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
