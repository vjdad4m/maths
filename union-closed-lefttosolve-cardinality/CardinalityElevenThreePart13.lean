import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape59 : OmissionShape := [(1,0), (1,0), (1,2), (3,3)]
private def elevenThreeCombo59 : ShapeLPCombo 11 := [
  (9, .union 11 770),
  (6, .union 11 771),
  (10, .union 11 1041),
  (6, .union 19 265),
  (15, .union 19 1281),
  (7, .union 19 1538),
  (7, .union 25 259),
  (5, .union 25 1282),
  (13, .union 26 259),
  (22, .union 28 1027),
  (14, .union 29 1537),
  (8, .union 30 529),
  (6, .union 30 1792),
  (14, .union 259 1033),
  (8, .union 265 784),
  (5, .union 265 1539),
  (5, .union 266 515),
  (8, .union 266 1027),
  (6, .union 266 1538),
  (17, .union 273 515),
  (3, .union 273 1282),
  (6, .union 274 521),
  (13, .union 274 522),
  (1, .union 274 1282),
  (1, .union 515 1033),
  (8, .union 515 1281),
  (10, .union 521 529),
  (3, .union 522 776),
  (7, .union 530 1282),
  (11, .union 530 1283),
  (7, .union 769 1041),
  (17, .union 769 1042),
  (15, .union 770 1034),
  (10, .union 771 1296),
  (7, .union 776 1537),
  (3, .union 784 1539),
  (6, .union 1282 1544),
  (4, .union 1283 1539),
  (8, .union 1288 1538),
  (8, .union 1552 1792),
  (1, .score 0),
  (1, .score 1),
  (3, .score 3),
  (3, .score 4),
  (2, .score 8),
  (3, .score 9),
  (3, .score 10),
  (188, .known 2047),
  (142, .known 2046),
  (142, .known 2045),
  (171, .known 2043)
]
private def elevenThreeMask59 : ℕ := 32198193548547399813606404086137353862516701901048079382458779577227580589993957680238209318512486245432048511558221451626436543343891957210315963610650157324287789861485167649383748260562953331857355850866130590363459621355361152363608994470791499006470848964804234096399894278193176941501542307030927425351579383977913710364577277810149532825438879540400366355730356966864451779230017950426294642855085508357252764978912103156344221956650989514981529876129851125152644624143117971765427898833132246574416704941751675072193837167424156615091407198194585355036703583102969546386768293812389209120777802906235509934081
private theorem elevenThreeMask59_checked : binaryLPSlots 11 elevenThreeShape59 elevenThreeMask59 := by decide +kernel
def elevenThreeProof59 : ShapeUnsat 11 elevenThreeShape59 [] := .leaf elevenThreeCombo59 (lpPass_from_binaryGeneric elevenThreeShape59 (shapeKnown 11 elevenThreeShape59) [] elevenThreeCombo59 elevenThreeMask59 elevenThreeMask59_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape60 : OmissionShape := [(1,0), (1,0), (1,2), (4,2)]
private def elevenThreeCombo60 : ShapeLPCombo 11 := [
  (3, .score 0),
  (3, .score 1),
  (6, .score 3),
  (4, .score 4),
  (6, .score 9),
  (6, .score 10),
  (294, .known 2047),
  (206, .known 2046),
  (206, .known 2045),
  (267, .known 2043)
]
def elevenThreeProof60 : ShapeUnsat 11 elevenThreeShape60 [] := .leaf elevenThreeCombo60 (by decide +kernel)

def elevenThreeShape61 : OmissionShape := [(1,0), (1,0), (1,2), (5,1)]
private def elevenThreeCombo61 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 10),
  (28, .known 2047),
  (23, .known 2046),
  (21, .known 2045),
  (25, .known 2043)
]
def elevenThreeProof61 : ShapeUnsat 11 elevenThreeShape61 [] := .leaf elevenThreeCombo61 (by decide +kernel)

def elevenThreeShape62 : OmissionShape := [(1,0), (1,0), (1,2), (6,0)]
private def elevenThreeCombo62 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 5),
  (27, .known 2047),
  (25, .known 2046),
  (20, .known 2045),
  (25, .known 2043)
]
def elevenThreeProof62 : ShapeUnsat 11 elevenThreeShape62 [] := .leaf elevenThreeCombo62 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
