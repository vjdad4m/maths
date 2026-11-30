import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape117 : OmissionShape := [(1,1), (1,1), (1,1), (3,2)]
private def elevenThreeCombo117 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 3),
  (5, .score 5),
  (3, .score 9),
  (5, .score 10),
  (262, .known 2047),
  (238, .known 2046),
  (238, .known 2043),
  (238, .known 2031)
]
def elevenThreeProof117 : ShapeUnsat 11 elevenThreeShape117 [] := .leaf elevenThreeCombo117 (by decide +kernel)

def elevenThreeShape118 : OmissionShape := [(1,1), (1,1), (1,1), (4,1)]
private def elevenThreeCombo118 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 5),
  (1, .score 10),
  (26, .known 2047),
  (24, .known 2046),
  (24, .known 2043),
  (24, .known 2031)
]
def elevenThreeProof118 : ShapeUnsat 11 elevenThreeShape118 [] := .leaf elevenThreeCombo118 (by decide +kernel)

def elevenThreeShape119 : OmissionShape := [(1,1), (1,1), (1,1), (5,0)]
private def elevenThreeCombo119 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 5),
  (1, .score 6),
  (26, .known 2047),
  (24, .known 2046),
  (24, .known 2043),
  (24, .known 2031)
]
def elevenThreeProof119 : ShapeUnsat 11 elevenThreeShape119 [] := .leaf elevenThreeCombo119 (by decide +kernel)

def elevenThreeShape120 : OmissionShape := [(1,1), (1,1), (1,2), (2,0), (2,0)]
private def elevenThreeCombo120 : ShapeLPCombo 11 := [
  (16, .union 11 1568),
  (2, .union 14 35),
  (11, .union 14 416),
  (3, .union 14 1576),
  (15, .union 15 448),
  (1, .union 15 1548),
  (2, .union 15 1568),
  (11, .union 35 1548),
  (12, .union 35 1920),
  (10, .union 44 387),
  (2, .union 44 448),
  (12, .union 44 1920),
  (17, .union 67 416),
  (7, .union 76 424),
  (11, .union 76 480),
  (3, .union 98 1920),
  (13, .union 112 418),
  (3, .union 112 1544),
  (10, .union 112 1920),
  (1, .union 114 1568),
  (5, .union 386 1548),
  (10, .union 386 1568),
  (11, .union 386 1648),
  (21, .union 387 1600),
  (23, .union 392 1539),
  (3, .union 392 1568),
  (26, .union 396 1538),
  (5, .union 396 1632),
  (6, .union 416 1544),
  (6, .union 424 1600),
  (8, .union 448 1576),
  (1, .union 448 1632),
  (3, .union 456 1568),
  (4, .union 480 1544),
  (8, .union 1539 1984),
  (13, .union 1544 1570),
  (4, .union 1548 1648),
  (9, .union 1548 1984),
  (1, .union 1576 1632),
  (7, .union 1632 1920),
  (3, .score 1),
  (3, .score 3),
  (2, .score 5),
  (3, .score 6),
  (2, .score 7),
  (2, .score 9),
  (173, .known 2047),
  (157, .known 2046),
  (157, .known 2043),
  (157, .known 2031)
]
private def elevenThreeMask120 : ℕ := 27905501734090599247896314841979767347771189065061586661331900113192396598130726285825115353438202942209992268848440802695696341262614473494526824117285734147797550020168380283728059825857389130440498339882002403241191801817970157084697740200742866302547312801536140864898311701743157301234886109831788344752793082008336983391125541325559337356102595130127003777271509569432725584156338691124333143982798257233550617779855645824408597273652556734679969956561805811522047060887466400082636524286522846936503838556713850449874853709660687937778012911232667166432137532377846934221981685522338394855905065687805839067137
private theorem elevenThreeMask120_checked : binaryLPSlots 11 elevenThreeShape120 elevenThreeMask120 := by decide +kernel
def elevenThreeProof120 : ShapeUnsat 11 elevenThreeShape120 [] := .leaf elevenThreeCombo120 (lpPass_from_binaryGeneric elevenThreeShape120 (shapeKnown 11 elevenThreeShape120) [] elevenThreeCombo120 elevenThreeMask120 elevenThreeMask120_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
