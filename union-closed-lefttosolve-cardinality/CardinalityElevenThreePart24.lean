import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape121 : OmissionShape := [(1,1), (1,1), (1,2), (2,2)]
private def elevenThreeCombo121 : ShapeLPCombo 11 := [
  (2, .union 11 515),
  (6, .union 11 588),
  (9, .union 11 1120),
  (9, .union 14 552),
  (5, .union 14 1058),
  (3, .union 14 1100),
  (2, .union 15 67),
  (12, .union 15 104),
  (1, .union 15 579),
  (5, .union 15 1036),
  (7, .union 35 624),
  (15, .union 35 1920),
  (1, .union 44 515),
  (5, .union 44 546),
  (5, .union 44 1090),
  (7, .union 44 1120),
  (9, .union 44 1548),
  (13, .union 67 120),
  (7, .union 67 1952),
  (11, .union 76 556),
  (17, .union 76 1920),
  (7, .union 98 1096),
  (2, .union 99 1027),
  (5, .union 99 1091),
  (2, .union 108 552),
  (4, .union 108 1538),
  (8, .union 108 1600),
  (17, .union 112 1027),
  (16, .union 112 1036),
  (4, .union 114 547),
  (1, .union 114 556),
  (2, .union 114 1136),
  (1, .union 114 1984),
  (4, .union 515 1932),
  (13, .union 515 1984),
  (11, .union 524 624),
  (15, .union 524 1136),
  (1, .union 547 624),
  (2, .union 578 584),
  (4, .union 578 1059),
  (4, .union 579 1568),
  (9, .union 584 1544),
  (5, .union 588 1036),
  (3, .union 608 1100),
  (4, .union 608 1568),
  (9, .union 608 1952),
  (1, .union 1027 1568),
  (1, .union 1059 1984),
  (5, .union 1064 1100),
  (5, .union 1064 1932),
  (5, .union 1068 1568),
  (6, .union 1068 1600),
  (3, .union 1096 1920),
  (1, .union 1136 1952),
  (2, .union 1539 1984),
  (4, .score 1),
  (3, .score 3),
  (2, .score 5),
  (2, .score 6),
  (2, .score 9),
  (2, .score 10),
  (175, .known 2047),
  (159, .known 2046),
  (159, .known 2043),
  (159, .known 2031)
]
private def elevenThreeMask121 : ℕ := 27905501734090599247896314841979767347771189065061586661331900113192396598130726285825115353438202942209992268848440802695696341262614473494526824117285734147797550020168380283728059825857389130440498339882002403241191801817970157084697740200742866302547312801536140864951133565475311871069211982304543223228210345817503345873978541195030777743667286542354639852325993835406627404872194478625368455325222424255011205940499975784069585417780891421880053147510205647405820828872193795001064344329970238868164171211342069202858265751574612412552494550010583082587472344929051676696570285973944603186211924800090413254657
private theorem elevenThreeMask121_checked : binaryLPSlots 11 elevenThreeShape121 elevenThreeMask121 := by decide +kernel
def elevenThreeProof121 : ShapeUnsat 11 elevenThreeShape121 [] := .leaf elevenThreeCombo121 (lpPass_from_binaryGeneric elevenThreeShape121 (shapeKnown 11 elevenThreeShape121) [] elevenThreeCombo121 elevenThreeMask121 elevenThreeMask121_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape122 : OmissionShape := [(1,1), (1,1), (1,2), (3,1)]
private def elevenThreeCombo122 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 3),
  (3, .score 5),
  (4, .score 6),
  (6, .score 10),
  (262, .known 2047),
  (238, .known 2046),
  (238, .known 2043),
  (238, .known 2031)
]
def elevenThreeProof122 : ShapeUnsat 11 elevenThreeShape122 [] := .leaf elevenThreeCombo122 (by decide +kernel)

def elevenThreeShape123 : OmissionShape := [(1,1), (1,1), (1,2), (4,0)]
private def elevenThreeCombo123 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 3),
  (5, .score 5),
  (3, .score 6),
  (5, .score 7),
  (262, .known 2047),
  (238, .known 2046),
  (238, .known 2043),
  (238, .known 2031)
]
def elevenThreeProof123 : ShapeUnsat 11 elevenThreeShape123 [] := .leaf elevenThreeCombo123 (by decide +kernel)

def elevenThreeShape124 : OmissionShape := [(1,1), (1,1), (1,3), (2,1)]
private def elevenThreeCombo124 : ShapeLPCombo 11 := [
  (2, .union 11 140),
  (12, .union 11 1888),
  (14, .union 14 1795),
  (2, .union 15 67),
  (3, .union 15 162),
  (10, .union 15 224),
  (5, .union 35 108),
  (14, .union 35 200),
  (3, .union 35 1792),
  (3, .union 35 1920),
  (12, .union 44 99),
  (10, .union 44 1184),
  (3, .union 44 1792),
  (3, .union 67 1184),
  (3, .union 67 1800),
  (17, .union 67 1804),
  (3, .union 76 1792),
  (14, .union 76 1824),
  (9, .union 76 1920),
  (3, .union 99 240),
  (2, .union 104 240),
  (12, .union 104 1856),
  (3, .union 108 240),
  (7, .union 108 1856),
  (7, .union 131 172),
  (14, .union 131 1036),
  (5, .union 131 1856),
  (12, .union 140 1216),
  (9, .union 140 1824),
  (3, .union 140 1920),
  (2, .union 162 240),
  (7, .union 162 1856),
  (2, .union 162 1888),
  (5, .union 163 204),
  (2, .union 163 1795),
  (9, .union 163 1824),
  (2, .union 172 224),
  (7, .union 172 1792),
  (14, .union 194 1027),
  (16, .union 195 1792),
  (10, .union 204 1920),
  (14, .union 224 1794),
  (2, .union 240 1216),
  (5, .union 240 1792),
  (2, .union 240 1795),
  (12, .union 240 1800),
  (2, .union 1794 1920),
  (3, .union 1888 1920),
  (3, .score 1),
  (3, .score 3),
  (2, .score 5),
  (2, .score 6),
  (2, .score 7),
  (3, .score 10),
  (173, .known 2047),
  (157, .known 2046),
  (157, .known 2043),
  (157, .known 2031)
]
private def elevenThreeMask124 : ℕ := 27905501734090599247896314841979767347771190316368468763137688833205017017033023605298070146749972090342944582082431923311580658025585209086475490525719438552036151283842422593676181449018173999035097647794318098325809637312570580021960695842621780969249252284658983105905892656827764596074760592624755586369353641316158350133370398127269259227572034004167160548304854879406536504193815038554113259168790255000593746173465979977113878577651002303512908697840450061554413212105020279564683672441885055509161941953862861706510125495735352680707923250176196273821904920443117677362797027318612755581186290214067685607425
private theorem elevenThreeMask124_checked : binaryLPSlots 11 elevenThreeShape124 elevenThreeMask124 := by decide +kernel
def elevenThreeProof124 : ShapeUnsat 11 elevenThreeShape124 [] := .leaf elevenThreeCombo124 (lpPass_from_binaryGeneric elevenThreeShape124 (shapeKnown 11 elevenThreeShape124) [] elevenThreeCombo124 elevenThreeMask124 elevenThreeMask124_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
