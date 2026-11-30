import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape45 : OmissionShape := [(1,0), (1,0), (1,1), (3,0), (4,0)]
private def elevenThreeCombo45 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 7),
  (29, .known 2047),
  (26, .known 2046),
  (16, .known 2045),
  (26, .known 2043)
]
def elevenThreeProof45 : ShapeUnsat 11 elevenThreeShape45 [] := .leaf elevenThreeCombo45 (by decide +kernel)

def elevenThreeShape46 : OmissionShape := [(1,0), (1,0), (1,1), (3,4)]
private def elevenThreeCombo46 : ShapeLPCombo 11 := [
  (6, .union 11 641),
  (11, .union 11 1537),
  (2, .union 13 131),
  (13, .union 13 386),
  (3, .union 13 643),
  (2, .union 13 896),
  (4, .union 13 1665),
  (2, .union 14 259),
  (9, .union 14 1154),
  (8, .union 14 1539),
  (7, .union 14 1664),
  (13, .union 15 770),
  (7, .union 15 1538),
  (9, .union 131 269),
  (9, .union 131 521),
  (6, .union 131 1034),
  (3, .union 131 1538),
  (9, .union 137 1408),
  (2, .union 138 1155),
  (8, .union 138 1281),
  (8, .union 140 642),
  (1, .union 140 1283),
  (8, .union 140 1538),
  (9, .union 141 1027),
  (11, .union 142 771),
  (2, .union 259 776),
  (11, .union 259 1036),
  (9, .union 259 1037),
  (1, .union 259 1666),
  (4, .union 259 1793),
  (9, .union 265 1154),
  (10, .union 266 515),
  (1, .union 268 385),
  (4, .union 268 898),
  (11, .union 268 1027),
  (11, .union 270 643),
  (8, .union 385 515),
  (3, .union 385 525),
  (4, .union 385 1283),
  (4, .union 385 1794),
  (8, .union 386 1792),
  (5, .union 387 522),
  (7, .union 387 526),
  (3, .union 387 1153),
  (2, .union 392 1794),
  (6, .union 515 1033),
  (4, .union 515 1408),
  (5, .union 522 1539),
  (7, .union 524 770),
  (10, .union 524 1281),
  (6, .union 525 1027),
  (4, .union 526 642),
  (14, .union 641 1282),
  (6, .union 642 1283),
  (3, .union 642 1537),
  (1, .union 643 1539),
  (2, .union 648 1027),
  (3, .union 769 1036),
  (17, .union 769 1153),
  (2, .union 770 1155),
  (4, .union 771 1154),
  (6, .union 896 1410),
  (5, .union 896 1792),
  (4, .union 897 1282),
  (1, .union 898 1666),
  (2, .union 1033 1537),
  (3, .union 1034 1537),
  (2, .union 1036 1664),
  (11, .union 1038 1155),
  (2, .union 1281 1544),
  (3, .union 1282 1666),
  (4, .union 1283 1538),
  (4, .union 1409 1664),
  (1, .score 0),
  (1, .score 1),
  (4, .score 3),
  (2, .score 7),
  (2, .score 8),
  (2, .score 9),
  (2, .score 10),
  (162, .known 2047),
  (122, .known 2046),
  (126, .known 2045),
  (147, .known 2043)
]
private def elevenThreeMask46 : ℕ := 32198164542026553675844999288737562860949238846885785217950631747208260416634304226783871894434683512911093542655987002440058500379421243495385088041379488461396403789577752890449730271625939557315839042399210944845198713357390830450847616120591792904478378554007158882202132685348651504235212557134821179628380538817320240600640941472108458968516240458024797536216807286966724337386219970952467317861412395645652229031671945081888582637594817121612047493308369341314148152644979949450967383208726281624658231815871992088516111599221922332165748195192557761150734246364574295361269418408962820492638247970638881941505
private theorem elevenThreeMask46_checked : binaryLPSlots 11 elevenThreeShape46 elevenThreeMask46 := by decide +kernel
def elevenThreeProof46 : ShapeUnsat 11 elevenThreeShape46 [] := .leaf elevenThreeCombo46 (lpPass_from_binaryGeneric elevenThreeShape46 (shapeKnown 11 elevenThreeShape46) [] elevenThreeCombo46 elevenThreeMask46 elevenThreeMask46_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape47 : OmissionShape := [(1,0), (1,0), (1,1), (4,3)]
private def elevenThreeCombo47 : ShapeLPCombo 11 := [
  (3, .score 0),
  (3, .score 1),
  (8, .score 3),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (300, .known 2047),
  (200, .known 2046),
  (200, .known 2045),
  (273, .known 2043)
]
def elevenThreeProof47 : ShapeUnsat 11 elevenThreeShape47 [] := .leaf elevenThreeCombo47 (by decide +kernel)

def elevenThreeShape48 : OmissionShape := [(1,0), (1,0), (1,1), (5,2)]
private def elevenThreeCombo48 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (29, .known 2047),
  (21, .known 2046),
  (21, .known 2045),
  (26, .known 2043)
]
def elevenThreeProof48 : ShapeUnsat 11 elevenThreeShape48 [] := .leaf elevenThreeCombo48 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
