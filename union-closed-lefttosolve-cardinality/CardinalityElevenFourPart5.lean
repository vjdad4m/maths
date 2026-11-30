import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourShape26 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (3,3)]
private def elevenFourCombo26 : ShapeLPCombo 11 := [
  (15, .union 7 280),
  (7, .union 7 1048),
  (5, .union 7 1538),
  (1, .union 7 1540),
  (3, .union 22 261),
  (4, .union 22 515),
  (1, .union 22 1030),
  (7, .union 22 1542),
  (9, .union 25 259),
  (11, .union 25 1286),
  (5, .union 26 261),
  (19, .union 26 517),
  (9, .union 27 262),
  (1, .union 27 517),
  (4, .union 27 1281),
  (5, .union 28 262),
  (10, .union 28 772),
  (3, .union 28 1030),
  (4, .union 28 1031),
  (11, .union 29 1030),
  (4, .union 30 518),
  (10, .union 30 519),
  (4, .union 30 1027),
  (6, .union 259 1030),
  (1, .union 259 1052),
  (6, .union 259 2016),
  (12, .union 261 1538),
  (9, .union 262 515),
  (1, .union 262 1283),
  (1, .union 280 518),
  (3, .union 281 1027),
  (4, .union 284 772),
  (2, .union 284 1030),
  (9, .union 515 536),
  (11, .union 518 1281),
  (6, .union 518 1284),
  (3, .union 518 1792),
  (5, .union 519 1792),
  (1, .union 536 1027),
  (3, .union 536 1029),
  (3, .union 536 1030),
  (3, .union 537 1031),
  (9, .union 538 1282),
  (8, .union 769 1029),
  (1, .union 769 1538),
  (4, .union 769 1542),
  (16, .union 770 1027),
  (2, .union 770 1540),
  (2, .union 772 1538),
  (10, .union 1029 1042),
  (9, .union 1031 2016),
  (11, .union 1048 1282),
  (7, .union 1052 1540),
  (7, .union 1283 1540),
  (12, .union 1284 1537),
  (3, .union 1537 1792),
  (2, .score 0),
  (1, .score 1),
  (1, .score 2),
  (4, .score 4),
  (2, .score 8),
  (2, .score 9),
  (2, .score 10),
  (157, .known 2047),
  (107, .known 2046),
  (121, .known 2045),
  (114, .known 2043),
  (143, .known 2039)
]
private def elevenFourMask26 : ℕ := 32316514871651511394307025435996498992867902119417654314613189855433727180573067483071277013980253522504964800589757356882068972451721608210625551633804076586491937843215641186860926860124557913955476016304013777203992991300158306122939123351931899507620048226617592393007072131533981564527382779606637650619535020171349064359276991173346662973292901863707016697318742774771172338296953513866524394355027560233017116036818029042007617173910051249982331982354699163926429943661089567471145512260822779782681949154729939044483437684884822498535587977982834182205105559158355248357305030776746417835968826164161962049665
private theorem elevenFourMask26_checked : binaryLPSlots 11 elevenFourShape26 elevenFourMask26 := by decide +kernel
def elevenFourProof26 : ShapeUnsat 11 elevenFourShape26 [] := .leaf elevenFourCombo26 (lpPass_from_binaryGeneric elevenFourShape26 (shapeKnown 11 elevenFourShape26) [] elevenFourCombo26 elevenFourMask26 elevenFourMask26_checked (by decide +kernel) (by decide +kernel))

def elevenFourShape27 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (4,2)]
private def elevenFourCombo27 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (6, .score 4),
  (5, .score 9),
  (5, .score 10),
  (243, .known 2047),
  (171, .known 2046),
  (171, .known 2045),
  (171, .known 2043),
  (221, .known 2039)
]
def elevenFourProof27 : ShapeUnsat 11 elevenFourShape27 [] := .leaf elevenFourCombo27 (by decide +kernel)

def elevenFourShape28 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (5,1)]
private def elevenFourCombo28 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 10),
  (23, .known 2047),
  (18, .known 2046),
  (18, .known 2045),
  (18, .known 2043),
  (21, .known 2039)
]
def elevenFourProof28 : ShapeUnsat 11 elevenFourShape28 [] := .leaf elevenFourCombo28 (by decide +kernel)

def elevenFourShape29 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (6,0)]
private def elevenFourCombo29 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 5),
  (22, .known 2047),
  (18, .known 2046),
  (18, .known 2045),
  (18, .known 2043),
  (20, .known 2039)
]
def elevenFourProof29 : ShapeUnsat 11 elevenFourShape29 [] := .leaf elevenFourCombo29 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
